import OEUpper
import TwoAxisAndAffineViews
import FloorAbove7_16

/-!
# Parabolic Wing `top45` Bridge, `topQuarter` Radius Audit Correction, Discrete `FloorAbove7_16`
# Wing Certificate, & Pure-`(P2)` Greedy Gap-Thinning (`Top45ParabolicWingBridge.lean`)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.IsPerm`,
`E34OE.distinctSumCount`, and `E34FloorAbove716.masses`
(ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`, ZERO `FloorBridge`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom `axiom`, ZERO warnings).

## Main Theorems (`E34Top45Wing`)

1. **Section 1 — Audit Catch on `topQuarter` (`[3T/4, T]`) Wing Radius (`α² ≤ 1/16`, NOT `1/8`):**
   - `perm_total_two_mul` & `perm_total_eq_div`: `2 * rangeSum π 0 n = n * (n + 1)` and
     `rangeSum π 0 n = n * (n + 1) / 2` for every `IsPerm n π`.
   - `asym_wing_prefix_sum_lower_bound`: for every `IsPerm n π` and `mA + mB ≤ n`,
     `(mA + mB) * (mA + mB + 1) ≤ 2 * (P(mA) + (T - P(n - mB)))`.
   - `topQuarter_asym_wing_radius_cap` & `topQuarter_wing_radius_cap`: under the `topQuarter`
     budget `4 * (P(m) + (T - P(n - m))) ≤ T` (`2 * m ≤ n`), distinct positive steps force
     `16 * m * m + 8 * m ≤ n * (n + 1)` (`α ≤ 1/4`, `α² ≤ 1/16`).
   - `topQuarter_alpha_sq_one_eighth_impossible`: for every `n ≥ 1`, `2 * m ≤ n`, and `IsPerm n π`,
     `4 * (P(m) + (T - P(n - m))) ≤ T` and `n * (n + 1) ≤ 8 * m * m` (`α² ≥ 1/8`) are
     **mutually contradictory (`False`)**.

2. **Section 2 — Asymmetric `top45` (`[11T/20, T]`) Wing Injection & Unclipped `499/500` Transfer:**
   - `top45_asym_wing_radius_cap` & `top45_sym_wing_radius_cap`: under the `top45` budget
     `20 * (P(mA) + (T - P(n - mB))) ≤ 9 * T` (`mA + mB ≤ n`), distinct positive steps yield
     `10 * (mA + mB) * (mA + mB + 1) ≤ 9 * T` and `20 * (mA + mB) * (mA + mB + 1) ≤ 9 * n * (n + 1)`
     (`80 * m * m + 40 * m ≤ 9 * n * (n + 1)` for `mA = mB = m`, unlocking `α² ≤ 9/80 = 0.1125`).
   - `asymWingABCollisions_le_top45Excess`: for ALL `mA + mB ≤ n` (zero `mA + mB < n` side
     hypothesis needed!) and `20 * (P(mA) + (T - P(n - mB))) ≤ 9 * T`, every additive collision in
     the asymmetric tip-wing sumset `A + B` injects 1-to-1 into `top45ExcessCollisions n π`
     (where `UnifyingErdos34Bound.allUpperLambda_top45_le` already certified the exact same
     `499/500 = 0.998` Bernstein weight!).
   - `asym_top45_parametric_transfer` & `asym_top45_breaks_7_16`: explicit `Prop`-conditional
     unclipped transfer from `100000 * S + 99800 * top45Excess ≤ 43785 * n² + C_u * n`
     (`499/500 = 99800/100000`), lowering `c` strictly below `7/16` whenever
     `7 * (r_den * s_den * c_den) < 19960 * (c_num * a_num * b_num)`.

3. **Section 3 — Exact Kernel-Certified `FloorAbove7_16.masses` (`N = 1024`) Audit:**
   - `floorAbove716_topQuarter_all_asym_lt_one_sixteenth` & `floorAbove716_topQuarter_vs_top45_cert`:
     pure kernel `decide +kernel` proof on the `> 7/16` relaxation witness `E34FloorAbove716.masses`
     that **every** symmetric or asymmetric `topQuarter` wing pair (`4 * (kA + kB) ≤ 1024`) is
     trapped at `α_A * α_B < 1/16` (peaking at `kA = kB = 128`, `α = 24998653 / 10^8 < 1/4`),
     whereas `top45` (`20 * (kA + kB) ≤ 9 * 1024`, `kA + kB ≤ 460`) unlocks symmetric `k = 230`
     (`α = 32952630 / 10^8 > 29/100`, `α² > 27/250 = 0.108 > 9/100`) and asymmetric `(234, 226)` /
     `(160, 300)` (`α_A * α_B > 1/10 > 9/100`).

4. **Section 4 — Pure-`(P2)` 5-Line Greedy `G`-Thinning & Short-Difference Extinction:**
   - `greedy_thin_min_gap`, `greedy_thin_eliminates_small_diffs`,
     `greedy_thin_P2_total_skipped_le`, `subseq_collisions_mono`,
     `greedy_gap_thinning`, & `thinned_short_diff_bound`:
     under `(P2)` ALONE (ZERO `(P1)` needed!), greedy `G`-thinning (`G ≥ 1`) of `A` (`mA + 1` pts)
     and `B` (`mB + 1` pts) deletes **at most `G - 1` points total across `A` and `B` combined**,
     preserves `Coll(A', B') ≤ Coll(A, B)`, guarantees minimum gap `≥ G` on both `A'` and `B'`,
     and forces `r_{A'-A'}(d) = r_{B'-B'}(d) = 0` **identically for all `1 ≤ d < G`**.
-/

set_option autoImplicit false

namespace E34Top45Wing

open E34OE E34TwoAxis

/-! ## Section 1: Audit Catch on `topQuarter` (`[3T/4, T]`) Wing Radius (`α² ≤ 1/16`, NOT `1/8`) -/

/-- For every permutation `IsPerm n π`, `2 * rangeSum π 0 n = n * (n + 1)`. -/
theorem perm_total_two_mul (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    2 * rangeSum π 0 n = n * (n + 1) := by
  have hle := E34OE.total_le n π hp
  have hge := E34TwoAxis.perm_interval_concentration n 0 n π hp (Nat.zero_le n) (Nat.le_refl n)
  have hz : rangeSum π 0 0 = 0 := rfl
  rw [Nat.sub_zero, hz, Nat.sub_zero] at hge
  omega

/-- For every permutation `IsPerm n π`, `rangeSum π 0 n = n * (n + 1) / 2`. -/
theorem perm_total_eq_div (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    rangeSum π 0 n = n * (n + 1) / 2 := by
  have h2 := perm_total_two_mul n π hp
  omega

/-- **Asymmetric Distinct-Step Wing Prefix-Sum Lower Bound:**
    For every `IsPerm n π` and `mA + mB ≤ n`, the `mA` left-wing entries and `mB` right-wing
    entries are `mA + mB` distinct positive integers, forcing
    `(mA + mB) * (mA + mB + 1) ≤ 2 * (P(mA) + (T - P(n - mB)))`. -/
theorem asym_wing_prefix_sum_lower_bound (n mA mB : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hm : mA + mB ≤ n) :
    (mA + mB) * (mA + mB + 1) ≤
      2 * (rangeSum π 0 mA + (rangeSum π 0 n - rangeSum π 0 (n - mB))) := by
  let I : List (Nat × Nat) := [(0, mA), (n - mB, n)]
  have hdisj : IntervalsDisjointIn n I := by
    simp only [I, IntervalsDisjointIn]
    refine ⟨Nat.zero_le mA, by omega, ?_, ⟨by omega, Nat.le_refl n, ?_, trivial⟩⟩
    · intro p hp_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      subst hp_mem
      exact Or.inl (by omega)
    · intro p hp_mem
      simp at hp_mem
  have hconc := E34TwoAxis.perm_multi_interval_concentration n π hp I hdisj
  have hcnt : intervalsCount I = mA + mB := by
    simp only [I, intervalsCount]
    omega
  have hwid : intervalsWidth π I =
      rangeSum π 0 mA + (rangeSum π 0 n - rangeSum π 0 (n - mB)) := by
    simp only [I, intervalsWidth]
    have hz : rangeSum π 0 0 = 0 := rfl
    rw [hz]
    omega
  rw [hcnt, hwid] at hconc
  exact hconc

/-- **Asymmetric `topQuarter` Wing Radius Cap:**
    Under `4 * (P(mA) + (T - P(n - mB))) ≤ T` (`T = n * (n + 1) / 2`, `mA + mB ≤ n`),
    `4 * (mA + mB) * (mA + mB + 1) ≤ n * (n + 1)`. -/
theorem topQuarter_asym_wing_radius_cap (n mA mB : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hm : mA + mB ≤ n)
    (hwing : 4 * (rangeSum π 0 mA + (n * (n + 1) / 2 - rangeSum π 0 (n - mB))) ≤
      n * (n + 1) / 2) :
    4 * (mA + mB) * (mA + mB + 1) ≤ n * (n + 1) := by
  have hT := perm_total_eq_div n π hp
  have h2T := perm_total_two_mul n π hp
  have hlb := asym_wing_prefix_sum_lower_bound n mA mB π hp hm
  rw [hT] at hlb h2T
  have hm1 : 2 * ((mA + mB) * (mA + mB + 1)) ≤
      4 * (rangeSum π 0 mA + (n * (n + 1) / 2 - rangeSum π 0 (n - mB))) := by
    omega
  have hassoc : 4 * (mA + mB) * (mA + mB + 1) = 4 * ((mA + mB) * (mA + mB + 1)) :=
    Nat.mul_assoc 4 (mA + mB) (mA + mB + 1)
  omega

/-- **Symmetric `topQuarter` Wing Radius Cap (`α² ≤ 1/16`, NOT `1/8`):**
    For EVERY `n m : Nat` (`2 * m ≤ n`) and `IsPerm n π` satisfying the `topQuarter` wing budget
    `4 * (P(m) + (T - P(n - m))) ≤ T` (`T = n * (n + 1) / 2`), distinct positive steps force
    `16 * m * m + 8 * m ≤ n * (n + 1)` (`α = m / n < 1/4`). -/
theorem topQuarter_wing_radius_cap (n m : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hm : 2 * m ≤ n)
    (hwing : 4 * (rangeSum π 0 m + (n * (n + 1) / 2 - rangeSum π 0 (n - m))) ≤
      n * (n + 1) / 2) :
    16 * m * m + 8 * m ≤ n * (n + 1) := by
  have hcap := topQuarter_asym_wing_radius_cap n m m π hp (by omega) hwing
  have hexp : 4 * (m + m) * (m + m + 1) = 16 * m * m + 8 * m := by grind
  rw [hexp] at hcap
  exact hcap

/-- Equivalent `rangeSum π 0 n` statement of `topQuarter_wing_radius_cap`. -/
theorem topQuarter_wing_radius_cap_rangeSum (n m : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hm : 2 * m ≤ n)
    (hwing : 4 * (rangeSum π 0 m + (rangeSum π 0 n - rangeSum π 0 (n - m))) ≤ rangeSum π 0 n) :
    16 * m * m + 8 * m ≤ n * (n + 1) := by
  rw [perm_total_eq_div n π hp] at hwing
  exact topQuarter_wing_radius_cap n m π hp hm hwing

/-- **Impossibility of `α² ≥ 1/8` under the `topQuarter` Wing Budget:**
    For EVERY `n ≥ 1`, `2 * m ≤ n`, and `IsPerm n π`, the `topQuarter` budget
    `4 * (P(m) + (T - P(n - m))) ≤ T` and `8 * m² ≥ n * (n + 1)` are mutually contradictory! -/
theorem topQuarter_alpha_sq_one_eighth_impossible (n m : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hn : 1 ≤ n) (hm : 2 * m ≤ n)
    (hwing : 4 * (rangeSum π 0 m + (n * (n + 1) / 2 - rangeSum π 0 (n - m))) ≤
      n * (n + 1) / 2)
    (halpha8 : n * (n + 1) ≤ 8 * m * m) :
    False := by
  have hcap := topQuarter_wing_radius_cap n m π hp hm hwing
  have hn_pos : 2 ≤ n * (n + 1) := by
    have : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hn (by omega)
    omega
  have hm_pos : 1 ≤ m := by
    by_cases hm0 : m = 0
    · subst hm0; simp at halpha8; omega
    · omega
  have h16 : 8 * m * m + 8 * m * m = 16 * m * m := by grind
  omega

/-! ## Section 2: Asymmetric `top45` (`[11T/20, T]`) Wing Injection & Parametric `< 7/16` Transfer -/

/-- Exact run-sum multiplicity `r_π(s) = #{0 ≤ i < j ≤ n : P(j) - P(i) = s}`
    (matching `E34CurvedReduction.runMult` and `E34Unifying`). -/
def runMult (n : Nat) (π : Nat → Nat) (s : Nat) : Nat :=
  (allConsecSums n π).countP (· == s)

/-- Top-45% excess collision count `∑_{s ∈ [11T/20, T]} (r_π(s) - 1)_+`
    (matching `E34Unifying.top45ExcessCollisions`, where `1 - Λ_C(s) ≥ 499/500 = 0.998`). -/
def top45ExcessCollisions (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  sumTo (fun s => if 11 * T ≤ 20 * (s + 1) then runMult n π (s + 1) - 1 else 0) T

/-- Top-quarter excess collision count `∑_{s ∈ [3T/4, T]} (r_π(s) - 1)_+`
    (matching `E34Unifying.topQuarterExcessCollisions`). -/
def topQuarterExcessCollisions (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  sumTo (fun s => if 3 * T ≤ 4 * (s + 1) then runMult n π (s + 1) - 1 else 0) T

theorem topQuarterExcess_le_top45Excess (n : Nat) (π : Nat → Nat) :
    topQuarterExcessCollisions n π ≤ top45ExcessCollisions n π := by
  have hmono : ∀ (f g : Nat → Nat) (k : Nat), (∀ s, s < k → f s ≤ g s) → sumTo f k ≤ sumTo g k := by
    intro f g k hle; induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih => simp only [sumTo]; exact Nat.add_le_add (ih (fun s hs => hle s (by omega))) (hle k (by omega))
  unfold topQuarterExcessCollisions top45ExcessCollisions
  apply hmono; intro s _
  split
  · have h45 : 11 * rangeSum π 0 n ≤ 20 * (s + 1) := by omega
    simp only [h45, ↓reduceIte]; exact Nat.le_refl _
  · exact Nat.zero_le _

/-- Asymmetric tip-wing prefix/suffix sumset list `{A_a + B_b : 0 ≤ a ≤ mA, 0 ≤ b ≤ mB}`,
    where `A_a = P(a)` and `B_b = T - P(n - b)`. -/
def asymWingABSumList (n mA mB : Nat) (π : Nat → Nat) : List Nat :=
  let T := rangeSum π 0 n
  (List.range (mA + 1)).flatMap fun a =>
    (List.range (mB + 1)).map fun b => rangeSum π 0 a + (T - rangeSum π 0 (n - b))

/-- Exact additive collision count `(mA + 1) * (mB + 1) - |A + B|` of the asymmetric tip-wing
    sumset `A + B` (reduces definitionally to `wingABCollisions n m π` when `mA = mB = m`). -/
def asymWingABCollisions (n mA mB : Nat) (π : Nat → Nat) : Nat :=
  (mA + 1) * (mB + 1) - (asymWingABSumList n mA mB π).eraseDups.length

/-- **Asymmetric `top45` Wing Radius Cap:**
    Whenever `IsPerm n π`, `mA + mB ≤ n`, and `20 * (P(mA) + (T - P(n - mB))) ≤ 9 * T`,
    distinct positive steps yield `10 * (mA + mB) * (mA + mB + 1) ≤ 9 * T` and
    `20 * (mA + mB) * (mA + mB + 1) ≤ 9 * (n * (n + 1))`. -/
theorem top45_asym_wing_radius_cap (n mA mB : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hm : mA + mB ≤ n)
    (hwing : 20 * (rangeSum π 0 mA + (rangeSum π 0 n - rangeSum π 0 (n - mB))) ≤
      9 * rangeSum π 0 n) :
    10 * (mA + mB) * (mA + mB + 1) ≤ 9 * rangeSum π 0 n ∧
    20 * (mA + mB) * (mA + mB + 1) ≤ 9 * (n * (n + 1)) := by
  have hlb := asym_wing_prefix_sum_lower_bound n mA mB π hp hm
  have h2T := perm_total_two_mul n π hp
  have hm10 := Nat.mul_le_mul_left 10 hlb
  have hassoc10 : 10 * ((mA + mB) * (mA + mB + 1)) = 10 * (mA + mB) * (mA + mB + 1) :=
    (Nat.mul_assoc 10 (mA + mB) (mA + mB + 1)).symm
  have hassoc20 : 2 * (10 * (mA + mB) * (mA + mB + 1)) = 20 * (mA + mB) * (mA + mB + 1) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [hassoc10] at hm10
  have h1 : 10 * (mA + mB) * (mA + mB + 1) ≤ 9 * rangeSum π 0 n := by omega
  refine ⟨h1, ?_⟩
  have h2 := Nat.mul_le_mul_left 2 h1
  rw [hassoc20] at h2
  omega

/-- **Symmetric `top45` Wing Radius Cap (`α² ≤ 9/80 = 0.1125`):**
    When `mA = mB = m` (`2 * m ≤ n`), the `top45` budget allows up to
    `80 * m * m + 40 * m ≤ 9 * (n * (n + 1))` (`α ≤ 3 / (4 √5) ≈ 0.33541`, `1.8×` larger `α²` than `topQuarter`). -/
theorem top45_sym_wing_radius_cap (n m : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hm : 2 * m ≤ n)
    (hwing : 20 * (rangeSum π 0 m + (rangeSum π 0 n - rangeSum π 0 (n - m))) ≤
      9 * rangeSum π 0 n) :
    80 * m * m + 40 * m ≤ 9 * (n * (n + 1)) := by
  have hcap := (top45_asym_wing_radius_cap n m m π hp (by omega) hwing).2
  have hexp : 20 * (m + m) * (m + m + 1) = 80 * m * m + 40 * m := by grind
  rwa [hexp] at hcap

private theorem flatMap_const_length {α β : Type} (L : List α) (k : Nat) (g : α → List β)
    (hg : ∀ x ∈ L, (g x).length = k) :
    (L.flatMap g).length = L.length * k := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hg x List.mem_cons_self, ih (fun y hy => hg y (List.mem_cons_of_mem x hy)), Nat.succ_mul]
    omega

private theorem asymWingABSumList_length (n mA mB : Nat) (π : Nat → Nat) :
    (asymWingABSumList n mA mB π).length = (mA + 1) * (mB + 1) := by
  unfold asymWingABSumList
  rw [flatMap_const_length _ (mB + 1) _ (fun _ _ => by simp), List.length_range]

private theorem list_len_sub_eraseDups_eq_sum_excess (L : List Nat) :
    L.length - L.eraseDups.length = (L.eraseDups.map (fun d => L.countP (· == d) - 1)).sum := by
  have h1 : (L.eraseDups.map (fun d => L.countP (· == d))).sum = L.length := by
    have hgo : ∀ (D K : List Nat), D.Nodup → (∀ x ∈ K, x ∈ D) →
        (D.map (fun d => K.countP (· == d))).sum = K.length := by
      intro D K hnd hcov; induction K with
      | nil =>
        have : ∀ (M : List Nat), (M.map (fun _ => 0)).sum = 0 := fun M => by
          induction M with | nil => rfl | cons _ ms ihm => simp [ihm]
        exact this D
      | cons x xs ih =>
        have hx : x ∈ D := hcov x List.mem_cons_self
        have hstep : (D.map (fun d => (x :: xs).countP (· == d))).sum =
            (D.map (fun d => (if x == d then 1 else 0) + xs.countP (· == d))).sum := by
          congr 1; apply List.map_congr_left; intro d _
          simp only [List.countP_cons]; cases (x == d) <;> omega
        have hadd : ∀ (M : List Nat) (f g : Nat → Nat),
            (M.map (fun d => f d + g d)).sum = (M.map f).sum + (M.map g).sum := by
          intro M f g; induction M with
          | nil => rfl
          | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; omega
        rw [hstep, hadd, ih (fun y hy => hcov y (List.mem_cons_of_mem x hy))]
        have hdel : ∀ (M : List Nat), M.Nodup →
            (M.map (fun d => if x == d then 1 else 0)).sum = if x ∈ M then 1 else 0 := by
          intro M hM; induction M with
          | nil => simp
          | cons a as iha =>
            have ⟨ha, has⟩ := List.nodup_cons.mp hM
            simp only [List.map_cons, List.sum_cons, iha has]
            by_cases hxa : x = a
            · subst hxa; simp [ha]
            · have hbf : (x == a) = false := by
                cases hc : (x == a)
                · rfl
                · exact False.elim (hxa (beq_iff_eq.mp hc))
              have hmem : (x ∈ a :: as) ↔ x ∈ as := by simp [hxa]
              rw [hbf]; simp [hmem]
        rw [hdel D hnd]; simp [hx]; omega
    exact hgo L.eraseDups L (E34TwoAxis.eraseDups_nodup L)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff L x).mpr hx)
  have h2 : (L.eraseDups.map (fun d => 1 + (L.countP (· == d) - 1))).sum =
      (L.eraseDups.map (fun d => L.countP (· == d))).sum := by
    congr 1; apply List.map_congr_left; intro d hd
    have hmem := (E34TwoAxis.mem_eraseDups_iff L d).mp hd
    have hpos : 1 ≤ L.countP (· == d) := by
      have hgo : ∀ (K : List Nat), d ∈ K → 1 ≤ K.countP (· == d) := by
        intro K hm; induction K with
        | nil => exact absurd hm List.not_mem_nil
        | cons a as iha =>
          simp only [List.countP_cons]
          rcases List.mem_cons.mp hm with rfl | hmas
          · simp
          · cases (a == d) <;> simp <;> have := iha hmas <;> omega
      exact hgo L hmem
    omega
  have h3 : ∀ (M : List Nat) (f : Nat → Nat),
      (M.map (fun d => 1 + f d)).sum = M.length + (M.map f).sum := by
    intro M f; induction M with
    | nil => simp
    | cons a as iha => simp only [List.map_cons, List.sum_cons, List.length_cons, iha]; omega
  rw [h3] at h2
  omega

private theorem sum_nodup_sublist_le (f : Nat → Nat) :
    ∀ (D K : List Nat), D.Nodup → (∀ x ∈ D, x ∈ K) → (D.map f).sum ≤ (K.map f).sum := by
  intro D K hnd hsub
  induction D generalizing K with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have hxK : x ∈ K := hsub x List.mem_cons_self
    let K' := K.filter (fun y => y != x)
    have hK_ge : (K.map f).sum ≥ f x + (K'.map f).sum := by
      have hle_sub : ∀ (a : Nat) (N : List Nat),
          ((N.filter (fun y => y != a)).map f).sum ≤ (N.map f).sum := by
        intro a N; induction N with
        | nil => exact Nat.le_refl 0
        | cons b bs ihb =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases (b != a) <;> simp <;> omega
      have hgo : ∀ (M : List Nat), x ∈ M →
          f x + ((M.filter (fun y => y != x)).map f).sum ≤ (M.map f).sum := by
        intro M hm; induction M with
        | nil => exact absurd hm List.not_mem_nil
        | cons a as iha =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          rcases List.mem_cons.mp hm with rfl | hmas
          · have hne : (x != x) = false := by simp [bne]
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have := hle_sub x as; omega
          · cases hc : (a == x)
            · have hne : (a != x) = true := by simp [bne, hc]
              simp only [hne, ↓reduceIte, List.map_cons, List.sum_cons]
              have := iha hmas; omega
            · have hae : a = x := beq_iff_eq.mp hc
              subst hae
              have hne : (a != a) = false := by simp [bne]
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              have := hle_sub a as; omega
      exact hgo K hxK
    have hih := ih K' hxs (fun y hy => by
      rw [List.mem_filter]
      refine ⟨hsub y (List.mem_cons_of_mem x hy), ?_⟩
      simp only [bne]
      cases hc : (y == x)
      · rfl
      · exact False.elim (hx ((beq_iff_eq.mp hc) ▸ hy)))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Asymmetric Tip-Wing Injection into `top45ExcessCollisions` (`asymWingABCollisions_le_top45Excess`):**
    For EVERY `IsPerm n π` and `mA + mB ≤ n` satisfying the `top45` wing budget
    `20 * (P(mA) + (T - P(n - mB))) ≤ 9 * T`, every additive collision in the asymmetric tip-wing
    sumset `A + B` injects 1-to-1 into `top45ExcessCollisions n π` (`[11T/20, T]`, weight `499/500`). -/
theorem asymWingABCollisions_le_top45Excess (n mA mB : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hm : mA + mB ≤ n)
    (hwing : 20 * (rangeSum π 0 mA + (rangeSum π 0 n - rangeSum π 0 (n - mB))) ≤
      9 * rangeSum π 0 n) :
    asymWingABCollisions n mA mB π ≤ top45ExcessCollisions n π := by
  by_cases hn0 : n = 0
  · subst hn0
    have hmA0 : mA = 0 := by omega
    have hmB0 : mB = 0 := by omega
    subst hmA0; subst hmB0
    have hlist : asymWingABSumList 0 0 0 π = [0] := rfl
    have hlen : ([0] : List Nat).eraseDups.length = 1 := by decide
    unfold asymWingABCollisions
    rw [hlist, hlen]
    exact Nat.zero_le _
  have hn1 : 1 ≤ n := by omega
  let T := rangeSum π 0 n
  have h2T := perm_total_two_mul n π hp
  have hT_pos : 1 ≤ T := by
    have : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hn1 (by omega)
    omega
  -- From 20 * (P(mA) + (T - P(n - mB))) ≤ 9 * T and T ≥ 1, deduce mA + mB < n automatically!
  have hm_lt : mA + mB < n := by
    by_cases heq : mA + mB = n
    · have hsub : n - mB = mA := by omega
      rw [hsub] at hwing
      have hle : rangeSum π 0 mA ≤ rangeSum π 0 n := by
        have hsp := E34OE.rangeSum_add π 0 mA (n - mA)
        have he : mA + (n - mA) = n := by omega
        rw [he] at hsp; omega
      omega
    · omega
  let W := asymWingABSumList n mA mB π
  have hW_len := asymWingABSumList_length n mA mB π
  unfold asymWingABCollisions
  rw [← hW_len, list_len_sub_eraseDups_eq_sum_excess W]
  have hmono_pre : ∀ i j, i ≤ j → rangeSum π 0 i ≤ rangeSum π 0 j := by
    intro i j hij
    have hsp := E34OE.rangeSum_add π 0 i (j - i)
    have he : i + (j - i) = j := by omega
    rw [he] at hsp; omega
  have hW_bd : ∀ w ∈ W, 20 * w ≤ 9 * T := by
    intro w hw
    simp only [W, asymWingABSumList, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    have h1 := hmono_pre a mA (by omega)
    have h2 := hmono_pre (n - mB) (n - b) (by omega)
    have h3 := hmono_pre (n - b) n (by omega)
    omega
  have hmult_dom : ∀ w, 20 * w ≤ 9 * T → W.countP (· == w) ≤ runMult n π (T - w) := by
    intro w _hw20
    unfold W asymWingABSumList runMult allConsecSums
    have hcp_fm : ∀ (L : List Nat) (g : Nat → List Nat) (p : Nat → Bool),
        (L.flatMap g).countP p = (L.map (fun x => (g x).countP p)).sum := by
      intro L g p; induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]
    rw [hcp_fm, hcp_fm]
    have hsp : List.range n =
        List.range (mA + 1) ++ (List.range (n - (mA + 1))).map (fun k => mA + 1 + k) := by
      have hgen : ∀ (a b : Nat),
          List.range (a + b) = List.range a ++ (List.range b).map (fun k => a + k) := by
        intro a b; induction b with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ,
              List.map_append, List.append_assoc]
          simp
      have he : mA + 1 + (n - (mA + 1)) = n := by omega
      conv => lhs; rw [← he]
      exact hgen (mA + 1) (n - (mA + 1))
    rw [hsp, List.map_append, List.sum_append]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    have hmap_le : ∀ (L : List Nat) (f g : Nat → Nat),
        (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g h; induction L with
      | nil => exact Nat.le_refl 0
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h x List.mem_cons_self)
          (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    apply hmap_le; intro a ha
    rw [List.mem_range] at ha
    have hcp_map : ∀ (L : List Nat) (f : Nat → Nat) (p : Nat → Bool),
        (L.map f).countP p = (L.filter (fun x => p (f x))).length := by
      intro L f p; induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.countP_cons, List.filter_cons, ih]
        cases p (f x) <;> simp
    rw [hcp_map, hcp_map]
    let L1 := (List.range (mB + 1)).filter
      (fun b => (rangeSum π 0 a + (T - rangeSum π 0 (n - b)) == w))
    let L2 := (List.range (n - a)).filter (fun d => (segSum π a (a + d) == T - w))
    change L1.length ≤ L2.length
    have hnd1 : L1.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
    let g : Nat → Nat := fun b => n - b - a - 1
    have hnd_map : (L1.map g).Nodup :=
      E34OE.nodup_map_on g L1 hnd1 (fun b1 hb1 b2 hb2 heq => by
        have hb1' := List.mem_range.mp (List.mem_filter.mp hb1).1
        have hb2' := List.mem_range.mp (List.mem_filter.mp hb2).1
        dsimp [g] at heq; omega)
    rw [← List.length_map g]
    apply E34OE.length_le_of_nodup_subset hnd_map
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨b, hbL1, rfl⟩ := hd
    have ⟨hbR, hbEq⟩ := List.mem_filter.mp hbL1
    have hbm : b < mB + 1 := List.mem_range.mp hbR
    have hweq : rangeSum π 0 a + (T - rangeSum π 0 (n - b)) = w := beq_iff_eq.mp hbEq
    have hseg := E34OE.seg_eq π a (g b)
    have hidx : a + (g b + 1) = n - b := by dsimp [g]; omega
    rw [hidx] at hseg
    have hle1 := hmono_pre a (n - b) (by omega)
    have hle2 := hmono_pre (n - b) n (by omega)
    have hseg_val : segSum π a (a + g b) = T - w := by omega
    rw [List.mem_filter, List.mem_range]
    exact ⟨by dsimp [g]; omega, beq_iff_eq.mpr hseg_val⟩
  have hsum_range_eq : top45ExcessCollisions n π =
      ((List.range T).map
        (fun i => if 11 * T ≤ 20 * (i + 1) then runMult n π (i + 1) - 1 else 0)).sum := by
    unfold top45ExcessCollisions
    exact (E34OE.sum_map_range _ T).symm
  rw [hsum_range_eq]
  let f : Nat → Nat := fun i => if 11 * T ≤ 20 * (i + 1) then runMult n π (i + 1) - 1 else 0
  let mapped : List Nat := W.eraseDups.map (fun w => T - w - 1)
  have hmap_nd : mapped.Nodup :=
    E34OE.nodup_map_on _ _ (E34TwoAxis.eraseDups_nodup W) (fun w1 hw1 w2 hw2 heq => by
      have h1 := hW_bd w1 ((E34TwoAxis.mem_eraseDups_iff W w1).mp hw1)
      have h2 := hW_bd w2 ((E34TwoAxis.mem_eraseDups_iff W w2).mp hw2)
      omega)
  have hmap_sub : ∀ x ∈ mapped, x ∈ List.range T := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx
    have h20 := hW_bd w ((E34TwoAxis.mem_eraseDups_iff W w).mp hw)
    rw [List.mem_range]; omega
  have h1 : (W.eraseDups.map (fun w => W.countP (· == w) - 1)).sum ≤ (mapped.map f).sum := by
    have hcomp : mapped.map f = W.eraseDups.map (fun w => f (T - w - 1)) := by
      simp only [mapped, List.map_map]; rfl
    rw [hcomp]
    have hmap_le : ∀ (L : List Nat) (g1 g2 : Nat → Nat),
        (∀ x ∈ L, g1 x ≤ g2 x) → (L.map g1).sum ≤ (L.map g2).sum := by
      intro L g1 g2 h; induction L with
      | nil => exact Nat.le_refl 0
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h x List.mem_cons_self)
          (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    apply hmap_le; intro w hw
    have h20 := hW_bd w ((E34TwoAxis.mem_eraseDups_iff W w).mp hw)
    have hdom := hmult_dom w h20
    dsimp [f]
    have he : T - w - 1 + 1 = T - w := by omega
    rw [he]
    have hq : 11 * T ≤ 20 * (T - w) := by omega
    simp only [hq, ↓reduceIte]; omega
  exact Nat.le_trans h1 (sum_nodup_sublist_le f mapped (List.range T) hmap_nd hmap_sub)

private theorem distinctSumCount_le_total (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    distinctSumCount n π ≤ rangeSum π 0 n := by
  unfold distinctSumCount
  have hnd : (allConsecSums n π).eraseDups.Nodup := E34OE.nodup_eraseDups _
  have hsub : ∀ s ∈ (allConsecSums n π).eraseDups,
      s ∈ (List.range (rangeSum π 0 n)).map (· + 1) := by
    intro s hs
    have hmem : s ∈ allConsecSums n π := List.mem_eraseDups.mp hs
    have hb := E34OE.sum_bounds n π (fun i hi => (hp.1 i hi).1) s hmem
    rw [List.mem_map]
    exact ⟨s - 1, List.mem_range.mpr (by omega), by omega⟩
  have hle := E34OE.length_le_of_nodup_subset hnd hsub
  simpa using hle

/-- **Parametric Unclipped `499/500` Asymmetric `top45` Wing Transfer (`THEORY` / conditional on `hFloor`):**
    Given the `UnifyingErdos34Bound` upper-conservation law
    `100000 * S(π) + 99800 * top45ExcessCollisions n π ≤ 43785 * n² + C_u * n`
    (`499 / 500 = 99800 / 100000`) and any forced asymmetric `top45` wing collision floor with
    wing ratios `a_num / r_den ≤ (mA + 1) / n`, `b_num / s_den ≤ (mB + 1) / n` and collision density
    `c_num / c_den`, `distinctSumCount n π` obeys the unclipped ceiling
    `0.43785 - (499 / 500) * (c_num * a_num * b_num) / (c_den * r_den * s_den)` for ALL `n`. -/
theorem asym_top45_parametric_transfer
    (c_num c_den a_num r_den b_num s_den : Nat)
    (_hcden : 0 < c_den) (_hrden : 0 < r_den) (_hsden : 0 < s_den)
    (hCons : ∃ N_u C_u : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_u ≤ n →
      100000 * distinctSumCount n π + 99800 * top45ExcessCollisions n π ≤
        43785 * (n * n) + C_u * n)
    (hFloor : ∃ N_w C_w : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_w ≤ n →
      ∃ mA mB : Nat,
        mA + mB ≤ n ∧
        20 * (rangeSum π 0 mA + (rangeSum π 0 n - rangeSum π 0 (n - mB))) ≤ 9 * rangeSum π 0 n ∧
        a_num * n ≤ r_den * (mA + 1) ∧
        b_num * n ≤ s_den * (mB + 1) ∧
        c_num * ((mA + 1) * (mB + 1)) ≤ c_den * asymWingABCollisions n mA mB π + C_w * n) :
    let D_w : Nat := r_den * s_den * c_den
    let sav : Nat := min (99800 * (c_num * a_num * b_num)) (43785 * D_w)
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π →
      (100000 * D_w) * distinctSumCount n π ≤ (43785 * D_w - sav) * (n * n) + C * n := by
  intro D_w sav
  obtain ⟨N_u, C_u, hU⟩ := hCons
  obtain ⟨N_w, C_w, hW⟩ := hFloor
  let N_th := max N_u N_w
  let C_cor : Nat := D_w * C_u + 99800 * (r_den * s_den) * C_w
  let C_big : Nat := max C_cor ((100000 * D_w) * (N_th + 1))
  refine ⟨C_big, fun n π hp => ?_⟩
  by_cases hn : N_th ≤ n
  · have hnu : N_u ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hnw : N_w ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hcons_n := hU n π hp hnu
    obtain ⟨mA, mB, hm, hwing, ha, hb, hcoll⟩ := hW n π hp hnw
    have hinj := asymWingABCollisions_le_top45Excess n mA mB π hp hm hwing
    have hab : (a_num * b_num) * (n * n) ≤ (r_den * s_den) * ((mA + 1) * (mB + 1)) := by
      have hm_ab := Nat.mul_le_mul ha hb
      have hL : (a_num * n) * (b_num * n) = (a_num * b_num) * (n * n) := by grind
      have hR : (r_den * (mA + 1)) * (s_den * (mB + 1)) = (r_den * s_den) * ((mA + 1) * (mB + 1)) := by grind
      rw [hL, hR] at hm_ab
      exact hm_ab
    have hcab : (c_num * a_num * b_num) * (n * n) ≤
        D_w * top45ExcessCollisions n π + ((r_den * s_den) * C_w) * n := by
      have h1 := Nat.mul_le_mul_left c_num hab
      have hL1 : c_num * ((a_num * b_num) * (n * n)) = (c_num * a_num * b_num) * (n * n) := by grind
      have hR1 : c_num * ((r_den * s_den) * ((mA + 1) * (mB + 1))) =
          (r_den * s_den) * (c_num * ((mA + 1) * (mB + 1))) := by grind
      rw [hL1, hR1] at h1
      have h2 := Nat.mul_le_mul_left (r_den * s_den)
        (Nat.le_trans hcoll (Nat.add_le_add_right (Nat.mul_le_mul_left c_den hinj) (C_w * n)))
      have hR2 : (r_den * s_den) * (c_den * top45ExcessCollisions n π + C_w * n) =
          D_w * top45ExcessCollisions n π + ((r_den * s_den) * C_w) * n := by
        dsimp [D_w]; grind
      rw [hR2] at h2
      exact Nat.le_trans h1 h2
    have hm_cons := Nat.mul_le_mul_left D_w hcons_n
    have hcL : D_w * (100000 * distinctSumCount n π + 99800 * top45ExcessCollisions n π) =
        (100000 * D_w) * distinctSumCount n π + 99800 * (D_w * top45ExcessCollisions n π) := by grind
    have hcR : D_w * (43785 * (n * n) + C_u * n) =
        (43785 * D_w) * (n * n) + (D_w * C_u) * n := by grind
    rw [hcL, hcR] at hm_cons
    have hm_floor := Nat.mul_le_mul_left 99800 hcab
    have hfL : 99800 * ((c_num * a_num * b_num) * (n * n)) =
        (99800 * (c_num * a_num * b_num)) * (n * n) := by grind
    have hfR : 99800 * (D_w * top45ExcessCollisions n π + ((r_den * s_den) * C_w) * n) =
        99800 * (D_w * top45ExcessCollisions n π) + (99800 * (r_den * s_den) * C_w) * n := by grind
    rw [hfL, hfR] at hm_floor
    have hsav : sav * (n * n) ≤ (99800 * (c_num * a_num * b_num)) * (n * n) :=
      Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    have hsplit : (43785 * D_w) * (n * n) = (43785 * D_w - sav) * (n * n) + sav * (n * n) := by
      have hle_sav : sav ≤ 43785 * D_w := Nat.min_le_right _ _
      rw [← Nat.add_mul, Nat.sub_add_cancel hle_sav]
    have hC_le : C_cor * n ≤ C_big * n := Nat.mul_le_mul_right n (Nat.le_max_left _ _)
    have hC_eq : (D_w * C_u) * n + (99800 * (r_den * s_den) * C_w) * n = C_cor * n := by
      dsimp [C_cor]; rw [← Nat.add_mul]
    omega
  · have hT := distinctSumCount_le_total n π hp
    have h2T := perm_total_two_mul n π hp
    have hle : rangeSum π 0 n ≤ (N_th + 1) * n := by
      have h1 : n + 1 ≤ 2 * (N_th + 1) := by omega
      have h2 := Nat.mul_le_mul_left n h1
      have he : n * (2 * (N_th + 1)) = 2 * ((N_th + 1) * n) := by grind
      omega
    have hmul := Nat.mul_le_mul_left (100000 * D_w) (Nat.le_trans hT hle)
    have hassoc : (100000 * D_w) * ((N_th + 1) * n) = ((100000 * D_w) * (N_th + 1)) * n := by grind
    rw [hassoc] at hmul
    have hC_le : ((100000 * D_w) * (N_th + 1)) * n ≤ C_big * n :=
      Nat.mul_le_mul_right n (Nat.le_max_right _ _)
    omega

/-- **Strict `< 7/16` Breaking Criterion via Asymmetric `top45` Wing Collisions (`THEORY`):**
    Whenever `7 * (r_den * s_den * c_den) < 19960 * (c_num * a_num * b_num)`
    (e.g. `c_num / c_den > 14 / 4491 ≈ 0.003117` at `α_A * α_B = 9 / 80`, or
    `c_num / c_den > 35 / 8982 ≈ 0.003897` at `α_A * α_B = 9 / 100`), the unclipped `top45`
    transfer lowers `distinctSumCount n π` strictly below `(7 / 16) n²` for all `n ≥ N_lt`! -/
theorem asym_top45_breaks_7_16
    (c_num c_den a_num r_den b_num s_den : Nat)
    (hcden : 0 < c_den) (hrden : 0 < r_den) (hsden : 0 < s_den)
    (hThresh : 7 * (r_den * s_den * c_den) < 19960 * (c_num * a_num * b_num))
    (hCons : ∃ N_u C_u : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_u ≤ n →
      100000 * distinctSumCount n π + 99800 * top45ExcessCollisions n π ≤
        43785 * (n * n) + C_u * n)
    (hFloor : ∃ N_w C_w : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_w ≤ n →
      ∃ mA mB : Nat,
        mA + mB ≤ n ∧
        20 * (rangeSum π 0 mA + (rangeSum π 0 n - rangeSum π 0 (n - mB))) ≤ 9 * rangeSum π 0 n ∧
        a_num * n ≤ r_den * (mA + 1) ∧
        b_num * n ≤ s_den * (mB + 1) ∧
        c_num * ((mA + 1) * (mB + 1)) ≤ c_den * asymWingABCollisions n mA mB π + C_w * n) :
    ∃ N_lt : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_lt ≤ n →
      16 * distinctSumCount n π < 7 * (n * n) := by
  let D_w : Nat := r_den * s_den * c_den
  let sav : Nat := min (99800 * (c_num * a_num * b_num)) (43785 * D_w)
  have hDw_pos : 0 < D_w := Nat.mul_pos (Nat.mul_pos hrden hsden) hcden
  obtain ⟨C, hC⟩ := asym_top45_parametric_transfer
    c_num c_den a_num r_den b_num s_den hcden hrden hsden hCons hFloor
  change ∀ (n : Nat) (π : Nat → Nat), IsPerm n π →
    (100000 * D_w) * distinctSumCount n π ≤ (43785 * D_w - sav) * (n * n) + C * n at hC
  have hgap_pos : 43785 * D_w - sav < 43750 * D_w := by
    dsimp [sav, D_w] at hThresh ⊢
    omega
  let margin : Nat := 43750 * D_w - (43785 * D_w - sav)
  have hmargin_pos : 1 ≤ margin := by dsimp [margin]; omega
  refine ⟨C + 1, fun n π hp hn => ?_⟩
  have hCn : C * n < margin * (n * n) := by
    have h1 : C < n := by omega
    have h2 : C * n < n * n := Nat.mul_lt_mul_of_pos_right h1 (by omega)
    have h3 : 1 * (n * n) ≤ margin * (n * n) := Nat.mul_le_mul_right (n * n) hmargin_pos
    omega
  have hbound := hC n π hp
  have hstrict : (100000 * D_w) * distinctSumCount n π < (43750 * D_w) * (n * n) := by
    have hsum : (43785 * D_w - sav) * (n * n) + margin * (n * n) = (43750 * D_w) * (n * n) := by
      rw [← Nat.add_mul]
      have hadd : (43785 * D_w - sav) + margin = 43750 * D_w := by
        dsimp [margin]
        have hle_lt : 43785 * D_w - sav ≤ 43750 * D_w := Nat.le_of_lt hgap_pos
        omega
      rw [hadd]
    omega
  -- Cancel 6250 * D_w > 0: 100000 = 6250 * 16 and 43750 = 6250 * 7!
  have hL : (100000 * D_w) * distinctSumCount n π = (6250 * D_w) * (16 * distinctSumCount n π) := by grind
  have hR : (43750 * D_w) * (n * n) = (6250 * D_w) * (7 * (n * n)) := by grind
  rw [hL, hR] at hstrict
  exact Classical.byContradiction fun hge => by
    have hle : 7 * (n * n) ≤ 16 * distinctSumCount n π := by omega
    have := Nat.mul_le_mul_left (6250 * D_w) hle
    omega

/-! ## Section 3: Exact Kernel-Certified `FloorAbove7_16.masses` (`N = 1024`) Audit -/

/-- `O(N)` prefix-sum accumulator `[acc, acc + m_0, acc + m_0 + m_1, ...]`. -/
def prefixSumsAux : List Nat → Nat → List Nat
  | [], acc => [acc]
  | x :: xs, acc => acc :: prefixSumsAux xs (acc + x)

/-- `O(N)` prefix-sum table of `L` (`k`-th entry equals `sumL (L.take k)` for all `k ≤ L.length`). -/
def prefixSums (L : List Nat) : List Nat :=
  prefixSumsAux L 0

private theorem sumL_take_add_acc :
    ∀ (L : List Nat) (acc k : Nat),
      (prefixSumsAux L acc).getD k (acc + E34FloorAbove716.sumL L) =
        acc + E34FloorAbove716.sumL (L.take k)
  | [], acc, 0 => by simp [prefixSumsAux, E34FloorAbove716.sumL]
  | [], acc, k + 1 => by simp [prefixSumsAux, List.getD, E34FloorAbove716.sumL]
  | x :: xs, acc, 0 => by simp [prefixSumsAux, List.getD, E34FloorAbove716.sumL]
  | x :: xs, acc, k + 1 => by
    have ih := sumL_take_add_acc xs (acc + x) k
    have hassoc : acc + x + E34FloorAbove716.sumL xs =
        acc + E34FloorAbove716.sumL (x :: xs) := by
      simp only [E34FloorAbove716.sumL]; omega
    rw [hassoc] at ih
    simp only [prefixSumsAux, List.getD, List.getElem?_cons_succ, List.take_succ_cons,
      E34FloorAbove716.sumL] at ih ⊢
    omega

theorem prefixSums_getD_eq_sumL_take (L : List Nat) (k : Nat) :
    (prefixSums L).getD k (E34FloorAbove716.sumL L) = E34FloorAbove716.sumL (L.take k) := by
  unfold prefixSums
  have h := sumL_take_add_acc L 0 k
  simpa using h

private theorem sumL_take_mono :
    ∀ (L : List Nat) {a b : Nat}, a ≤ b →
      E34FloorAbove716.sumL (L.take a) ≤ E34FloorAbove716.sumL (L.take b)
  | [], _, _, _ => by simp [E34FloorAbove716.sumL]
  | _ :: _, 0, _, _ => by simp [E34FloorAbove716.sumL]
  | _ :: _, a + 1, 0, hab => by omega
  | x :: xs, a + 1, b + 1, hab => by
    simp only [List.take_succ_cons, E34FloorAbove716.sumL]
    have ih := sumL_take_mono xs (Nat.le_of_succ_le_succ hab)
    omega

/-- Pure kernel check across the entire `topQuarter` frontier `kA + kB = 256` (`0 ≤ kA ≤ 256`):
    verifies `16 * cum(kA) * cum_rev(256 - kA) < Q * Q` at every frontier split. -/
def checkTopQuarterFrontier : Bool :=
  let P := prefixSums E34FloorAbove716.masses
  let R := prefixSums E34FloorAbove716.masses.reverse
  let Q := E34FloorAbove716.Q
  (List.range 257).all fun kA =>
    let kB := 256 - kA
    decide (16 * P.getD kA Q * R.getD kB Q < Q * Q)

theorem h_topQuarter_frontier : checkTopQuarterFrontier = true := by
  decide +kernel

/-- **Universal Asymmetric `topQuarter` Trap on `FloorAbove7_16.masses` (`N = 1024`):**
    For EVERY symmetric or asymmetric wing pair `(kA, kB)` satisfying `4 * (kA + kB) ≤ 1024`
    (`kA + kB ≤ 256`, i.e. `y_A + y_B ≤ 1/4`), the discrete `> 7/16` optimizer `f*` satisfies
    `16 * cum(kA) * cum_rev(kB) < Q²` (`α_A * α_B < 1/16`, never reaching `1/8`)! -/
theorem floorAbove716_topQuarter_all_asym_lt_one_sixteenth (kA kB : Nat)
    (hbudget : 4 * (kA + kB) ≤ E34FloorAbove716.N) :
    16 * E34FloorAbove716.sumL (E34FloorAbove716.masses.take kA) *
      E34FloorAbove716.sumL (E34FloorAbove716.masses.reverse.take kB) <
      E34FloorAbove716.Q * E34FloorAbove716.Q := by
  have hN : E34FloorAbove716.N = 1024 := rfl
  rw [hN] at hbudget
  have hkA_le : kA ≤ 256 := by omega
  have hkB_le : kB ≤ 256 - kA := by omega
  have hmonoB := sumL_take_mono E34FloorAbove716.masses.reverse hkB_le
  have hmul : 16 * E34FloorAbove716.sumL (E34FloorAbove716.masses.take kA) *
      E34FloorAbove716.sumL (E34FloorAbove716.masses.reverse.take kB) ≤
    16 * E34FloorAbove716.sumL (E34FloorAbove716.masses.take kA) *
      E34FloorAbove716.sumL (E34FloorAbove716.masses.reverse.take (256 - kA)) :=
    Nat.mul_le_mul_left _ hmonoB
  have hfront := h_topQuarter_frontier
  unfold checkTopQuarterFrontier at hfront
  rw [List.all_eq_true] at hfront
  have hmem : kA ∈ List.range 257 := List.mem_range.mpr (by omega)
  have hk_ok := decide_eq_true_eq.mp (hfront kA hmem)
  have hsum_P : E34FloorAbove716.sumL E34FloorAbove716.masses = E34FloorAbove716.Q :=
    E34FloorAbove716.mass_ok
  have hrev_eq : E34FloorAbove716.masses.reverse = E34FloorAbove716.masses := by
    decide +kernel
  have hsum_R : E34FloorAbove716.sumL E34FloorAbove716.masses.reverse = E34FloorAbove716.Q := by
    rw [hrev_eq]; exact hsum_P
  have hP_eq := prefixSums_getD_eq_sumL_take E34FloorAbove716.masses kA
  have hR_eq := prefixSums_getD_eq_sumL_take E34FloorAbove716.masses.reverse (256 - kA)
  rw [hsum_P] at hP_eq
  rw [hsum_R] at hR_eq
  rw [hP_eq, hR_eq] at hk_ok
  exact Nat.lt_of_le_of_lt hmul hk_ok

/-- **Exact Kernel-Certified `FloorAbove7_16.masses` Comparison (`topQuarter` vs `top45`):**
    On the actual `N = 1024` discrete optimizer `E34FloorAbove716.masses` (`Q = 10^8`):
    1. `masses` is palindromic (`masses.reverse = masses`).
    2. At the symmetric `topQuarter` ceiling `k = 128` (`P/T = 1/8`, `2 * 128 = 256 = N / 4`),
       `cum(128) = 24998653` (`α = 0.24998653 < 1/4`, parabolic ratio `y / (2 α²) ∈ (1.0001, 1.0002)`),
       and **every** `(kA, kB)` with `4 * (kA + kB) ≤ N` obeys `α_A * α_B < 1/16`.
    3. Under `top45` (`20 * (kA + kB) ≤ 9 * N`, i.e. `kA + kB ≤ 460`):
       - symmetric `k = 200` (`y = 200/1024`, pure parabolic `y / (2 α²) < 101/100`) achieves
         `cum(200) = 31103637` (`α > 31/100`, `α² > 9/100`);
       - symmetric `k = 230` (`20 * 460 ≤ 9 * 1024`) achieves `cum(230) = 32952630`
         (`α > 29/100`, `α² > 27/250 = 0.108 > 9/100 > 1/16`);
       - asymmetric `(234, 226)` strictly exceeds symmetric `(230, 230)` (`α_A * α_B > 27/250`),
         and strongly asymmetric `(160, 300)` (`160 + 300 = 460`) still achieves `α_A * α_B > 1/10 > 9/100`! -/
theorem floorAbove716_topQuarter_vs_top45_cert :
    let M := E34FloorAbove716.masses
    let Q := E34FloorAbove716.Q
    let N := E34FloorAbove716.N
    M.reverse = M ∧
    -- Symmetric topQuarter cap k = 128 (y = 1/8): α = 0.24998653 < 1/4, y/(2α²) ∈ (1.0001, 1.0002)
    E34FloorAbove716.sumL (M.take 128) = 24998653 ∧
    4 * E34FloorAbove716.sumL (M.take 128) < Q ∧
    10001 * (2 * N * (24998653 * 24998653)) < 10000 * (128 * (Q * Q)) ∧
    10000 * (128 * (Q * Q)) < 10002 * (2 * N * (24998653 * 24998653)) ∧
    -- Pure-parabolic top45 interior k = 200: α = 0.31103637, α² > 9/100, y/(2α²) < 101/100
    20 * (200 + 200) ≤ 9 * N ∧
    E34FloorAbove716.sumL (M.take 200) = 31103637 ∧
    9 * (Q * Q) < 100 * (31103637 * 31103637) ∧
    100 * (200 * (Q * Q)) < 101 * (2 * N * (31103637 * 31103637)) ∧
    -- Symmetric top45 frontier k = 230: α = 0.32952630 > 29/100, α² > 27/250 = 0.108 > 9/100
    20 * (230 + 230) ≤ 9 * N ∧
    E34FloorAbove716.sumL (M.take 230) = 32952630 ∧
    29 * Q < 100 * E34FloorAbove716.sumL (M.take 230) ∧
    27 * (Q * Q) < 250 * (E34FloorAbove716.sumL (M.take 230) *
      E34FloorAbove716.sumL (M.reverse.take 230)) ∧
    -- Asymmetric top45 pairs (234, 226) and (160, 300):
    20 * (234 + 226) ≤ 9 * N ∧
    E34FloorAbove716.sumL (M.take 230) * E34FloorAbove716.sumL (M.reverse.take 230) <
      E34FloorAbove716.sumL (M.take 234) * E34FloorAbove716.sumL (M.reverse.take 226) ∧
    20 * (160 + 300) ≤ 9 * N ∧
    10 * (Q * Q) < 100 * (E34FloorAbove716.sumL (M.take 160) *
      E34FloorAbove716.sumL (M.reverse.take 300)) := by
  decide +kernel

/-! ## Section 4: Pure-`(P2)` 5-Line Greedy `G`-Thinning & Short-Difference Extinction -/

/-- Auxiliary greedy `G`-thinning scan: starting from `lastKept`, scans `cur, …, cur + rem - 1`
    and retains `cur` whenever `G ≤ A cur - A lastKept`. -/
def greedyThinAux (A : Nat → Nat) (G : Nat) : Nat → Nat → Nat → List Nat
  | _, _, 0 => []
  | lastKept, cur, rem + 1 =>
    if G ≤ A cur - A lastKept then
      cur :: greedyThinAux A G cur (cur + 1) rem
    else
      greedyThinAux A G lastKept (cur + 1) rem

/-- Complementary list of indices skipped during greedy `G`-thinning. -/
def greedySkippedAux (A : Nat → Nat) (G : Nat) : Nat → Nat → Nat → List Nat
  | _, _, 0 => []
  | lastKept, cur, rem + 1 =>
    if G ≤ A cur - A lastKept then
      greedySkippedAux A G cur (cur + 1) rem
    else
      cur :: greedySkippedAux A G lastKept (cur + 1) rem

/-- Greedy `G`-separated index subsequence of `{0, 1, …, m}` (`0` is always kept). -/
def greedyThinIndices (A : Nat → Nat) (m G : Nat) : List Nat :=
  0 :: greedyThinAux A G 0 1 m

/-- Skipped indices in `{1, …, m}` removed by greedy `G`-thinning. -/
def greedySkippedIndices (A : Nat → Nat) (m G : Nat) : List Nat :=
  greedySkippedAux A G 0 1 m

/-- Difference multiplicity `r_{A'-A'}(d)` on a subsequence of indices `I`. -/
def subseqDiffMult (A : Nat → Nat) (I : List Nat) (d : Nat) : Nat :=
  (I.flatMap fun u => I.map fun v => if u < v ∧ A v - A u = d then 1 else 0).sum

/-- Subsequence sumset list `{A i + B j : i ∈ IA, j ∈ IB}`. -/
def subseqABSumList (A B : Nat → Nat) (IA IB : List Nat) : List Nat :=
  IA.flatMap fun i => IB.map fun j => A i + B j

/-- Subsequence `A' + B'` collision count `|IA| * |IB| - |A' + B'|`. -/
def subseqABCollisions (A B : Nat → Nat) (IA IB : List Nat) : Nat :=
  IA.length * IB.length - (subseqABSumList A B IA IB).eraseDups.length

theorem greedyThin_add_skipped_length (A : Nat → Nat) (m G : Nat) :
    (greedyThinIndices A m G).length + (greedySkippedIndices A m G).length = m + 1 := by
  have haux : ∀ (lastKept cur rem : Nat),
      (greedyThinAux A G lastKept cur rem).length +
        (greedySkippedAux A G lastKept cur rem).length = rem := by
    intro lastKept cur rem
    induction rem generalizing lastKept cur with
    | zero => rfl
    | succ r ih =>
      simp only [greedyThinAux, greedySkippedAux]
      split
      · simp only [List.length_cons]; have := ih cur (cur + 1); omega
      · simp only [List.length_cons]; have := ih lastKept (cur + 1); omega
  unfold greedyThinIndices greedySkippedIndices
  simp only [List.length_cons]
  have := haux 0 1 m
  omega

private theorem mono_le_of_step_le (A : Nat → Nat) (m : Nat)
    (hmono : ∀ i < m, A i ≤ A (i + 1)) :
    ∀ {u v : Nat}, u ≤ v → v ≤ m → A u ≤ A v := by
  intro u v huv hvm
  induction v with
  | zero =>
    have hu0 : u = 0 := by omega
    subst hu0; exact Nat.le_refl _
  | succ k ih =>
    by_cases huk : u ≤ k
    · exact Nat.le_trans (ih huk (by omega)) (hmono k (by omega))
    · have hueq : u = k + 1 := by omega
      subst hueq; exact Nat.le_refl _

private theorem strict_lt_of_step_pos (A : Nat → Nat) (m : Nat)
    (hinc : ∀ i < m, A i < A (i + 1)) :
    ∀ {u v : Nat}, u < v → v ≤ m → A u < A v := by
  intro u v huv hvm
  induction v with
  | zero => omega
  | succ k ih =>
    by_cases huk : u < k
    · exact Nat.lt_trans (ih huk (by omega)) (hinc k (by omega))
    · have hueq : u = k := by omega
      subst hueq; exact hinc u (by omega)

private theorem greedyThinAux_mem_bounds (A : Nat → Nat) (G : Nat) :
    ∀ (lastKept cur rem x : Nat),
      x ∈ greedyThinAux A G lastKept cur rem → cur ≤ x ∧ x < cur + rem := by
  intro lastKept cur rem
  induction rem generalizing lastKept cur with
  | zero => intro x hx; simp [greedyThinAux] at hx
  | succ r ih =>
    intro x hx
    simp only [greedyThinAux] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hrest
      · omega
      · have hb := ih cur (cur + 1) x hrest; omega
    · have hb := ih lastKept (cur + 1) x hx; omega

private theorem greedyThinAux_pairwise_gap (A : Nat → Nat) (m G : Nat)
    (hmono : ∀ i < m, A i ≤ A (i + 1)) :
    ∀ (lastKept cur rem : Nat),
      lastKept < cur → cur + rem ≤ m + 1 →
      List.Pairwise (fun u v => u < v ∧ G ≤ A v - A u)
        (lastKept :: greedyThinAux A G lastKept cur rem) := by
  intro lastKept cur rem
  induction rem generalizing lastKept cur with
  | zero =>
    intro _ _
    simp [greedyThinAux]
  | succ r ih =>
    intro hlt hhi
    simp only [greedyThinAux]
    split
    · rename_i hgap
      have hsub := ih cur (cur + 1) (by omega) (by omega)
      refine List.Pairwise.cons ?_ hsub
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv_tail
      · exact ⟨hlt, hgap⟩
      · have hb := greedyThinAux_mem_bounds A G cur (cur + 1) r v hv_tail
        have h1 : A lastKept ≤ A cur := mono_le_of_step_le A m hmono (by omega) (by omega)
        have h2 : A cur ≤ A v := mono_le_of_step_le A m hmono (by omega) (by omega)
        exact ⟨by omega, by omega⟩
    · exact ih lastKept (cur + 1) (by omega) (by omega)

/-- **Greedy `G`-Thinning Minimum-Gap & Sortedness Theorem (`greedy_thin_min_gap`):**
    For ANY nondecreasing sequence `A` on `0..m` and any `G : Nat`:
    1. `greedyThinIndices A m G` is `Nodup` and every index lies in `0..m`;
    2. Every pair of retained indices `u, v` (in list order, or with `u < v`) satisfies
       `u < v ∧ G ≤ A v - A u`! -/
theorem greedy_thin_min_gap (A : Nat → Nat) (m G : Nat)
    (hmono : ∀ i < m, A i ≤ A (i + 1)) :
    List.Pairwise (fun u v => u < v ∧ G ≤ A v - A u) (greedyThinIndices A m G) ∧
    (greedyThinIndices A m G).Nodup ∧
    (∀ i ∈ greedyThinIndices A m G, i ≤ m) ∧
    (∀ u ∈ greedyThinIndices A m G, ∀ v ∈ greedyThinIndices A m G,
      u < v → G ≤ A v - A u) := by
  have hpw := greedyThinAux_pairwise_gap A m G hmono 0 1 m (by omega) (by omega)
  have hnd : (greedyThinIndices A m G).Nodup := by
    have hgo : ∀ (L : List Nat),
        List.Pairwise (fun u v => u < v ∧ G ≤ A v - A u) L → L.Nodup := by
      intro L h; induction h with
      | nil => exact List.nodup_nil
      | @cons a as hrel _ ih =>
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
        have := (hrel a hm).1; omega
    exact hgo _ hpw
  have hbd : ∀ i ∈ greedyThinIndices A m G, i ≤ m := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | htail
    · exact Nat.zero_le m
    · have hb := greedyThinAux_mem_bounds A G 0 1 m i htail
      omega
  have hall_lt : ∀ u ∈ greedyThinIndices A m G, ∀ v ∈ greedyThinIndices A m G,
      u < v → G ≤ A v - A u := by
    have hgo : ∀ (L : List Nat),
        List.Pairwise (fun x y => x < y ∧ G ≤ A y - A x) L →
        ∀ u ∈ L, ∀ v ∈ L, u < v → G ≤ A v - A u := by
      intro L h; induction h with
      | nil => intro u hu; simp at hu
      | @cons a as hrel _ ih =>
        intro u hu v hv huv
        rcases List.mem_cons.mp hu with rfl | hu_as
        · rcases List.mem_cons.mp hv with rfl | hv_as
          · omega
          · exact (hrel v hv_as).2
        · rcases List.mem_cons.mp hv with rfl | hv_as
          · have := (hrel u hu_as).1; omega
          · exact ih u hu_as v hv_as huv
    exact hgo _ hpw
  exact ⟨hpw, hnd, hbd, hall_lt⟩

/-- **Exact Extinction of All Differences `< G` (`greedy_thin_eliminates_small_diffs`):**
    On the `G`-thinned subsequence `A' = greedyThinIndices A m G`, `r_{A'-A'}(d) = 0`
    IDENTICALLY for every `d < G`! -/
theorem greedy_thin_eliminates_small_diffs (A : Nat → Nat) (m G d : Nat)
    (hmono : ∀ i < m, A i ≤ A (i + 1)) (hd : d < G) :
    subseqDiffMult A (greedyThinIndices A m G) d = 0 := by
  have hgap := (greedy_thin_min_gap A m G hmono).2.2.2
  unfold subseqDiffMult
  let I := greedyThinIndices A m G
  have hzero : ∀ (L : List Nat), (∀ u ∈ L, u ∈ I) →
      (L.flatMap fun u => I.map fun v => if u < v ∧ A v - A u = d then 1 else 0).sum = 0 := by
    intro L hsub; induction L with
    | nil => rfl
    | cons u us ih =>
      simp only [List.flatMap_cons, List.sum_append]
      have hinner : (I.map fun v => if u < v ∧ A v - A u = d then 1 else 0).sum = 0 := by
        have hgo : ∀ (K : List Nat), (∀ v ∈ K, v ∈ I) →
            (K.map fun v => if u < v ∧ A v - A u = d then 1 else 0).sum = 0 := by
          intro K hK; induction K with
          | nil => rfl
          | cons v vs ihK =>
            simp only [List.map_cons, List.sum_cons]
            have huI : u ∈ I := hsub u List.mem_cons_self
            have hvI : v ∈ I := hK v List.mem_cons_self
            have hnot : ¬ (u < v ∧ A v - A u = d) := by
              intro ⟨huv, heq⟩
              have := hgap u huI v hvI huv
              omega
            simp only [hnot, ↓reduceIte, Nat.zero_add]
            exact ihK (fun w hw => hK w (List.mem_cons_of_mem v hw))
        exact hgo I (fun v hv => hv)
      rw [hinner, Nat.zero_add]
      exact ih (fun w hw => hsub w (List.mem_cons_of_mem u hw))
  exact hzero I (fun u hu => hu)

private theorem greedySkippedAux_props (A : Nat → Nat) (m G : Nat)
    (hinc : ∀ i < m, A i < A (i + 1)) :
    ∀ (lastKept cur rem : Nat),
      lastKept < cur → cur + rem ≤ m + 1 →
      List.Pairwise (· < ·) (greedySkippedAux A G lastKept cur rem) ∧
      ∀ s ∈ greedySkippedAux A G lastKept cur rem,
        cur ≤ s ∧ s ≤ m ∧ 1 ≤ A s - A (s - 1) ∧ A s - A (s - 1) < G := by
  intro lastKept cur rem
  induction rem generalizing lastKept cur with
  | zero =>
    intro _ _
    simp [greedySkippedAux]
  | succ r ih =>
    intro hlt hhi
    simp only [greedySkippedAux]
    by_cases hgap : G ≤ A cur - A lastKept
    · simp only [hgap, ↓reduceIte]
      obtain ⟨hpw, hmem⟩ := ih cur (cur + 1) (by omega) (by omega)
      refine ⟨hpw, fun s hs => ?_⟩
      have hb := hmem s hs
      exact ⟨by omega, hb.2.1, hb.2.2.1, hb.2.2.2⟩
    · simp only [hgap, ↓reduceIte]
      obtain ⟨hpw, hmem⟩ := ih lastKept (cur + 1) (by omega) (by omega)
      refine ⟨List.Pairwise.cons ?_ hpw, ?_⟩
      · intro y hy
        have hb := (hmem y hy).1
        omega
      · intro s hs
        rcases List.mem_cons.mp hs with heq | hrest
        · subst s
          have hcur_pos : 1 ≤ cur := by omega
          have hcur_m : cur ≤ m := by omega
          have hle_last : A lastKept ≤ A (cur - 1) :=
            mono_le_of_step_le A m (fun i hi => Nat.le_of_lt (hinc i hi)) (by omega) (by omega)
          have hstep_pos : A (cur - 1) < A cur := by
            have heq2 : cur - 1 + 1 = cur := by omega
            have h1 := hinc (cur - 1) (by omega)
            rwa [heq2] at h1
          exact ⟨Nat.le_refl cur, hcur_m, by omega, by omega⟩
        · have hb := hmem s hrest
          exact ⟨by omega, hb.2.1, hb.2.2.1, hb.2.2.2⟩

/-- **5-Line Pure-`(P2)` Greedy Thinning Skipped-Point Bound (`greedy_thin_P2_total_skipped_le`):**
    Under `(P2)` ALONE (all `mA + mB` steps `A(i+1) - A i` for `i < mA` and `B(j+1) - B j` for
    `j < mB` are pairwise distinct positive integers — ZERO `(P1)` needed!), every skipped index
    `s` in `A` or `B` has immediate predecessor step `d(s - 1) ∈ {1, …, G - 1}`, so the **total**
    number of skipped elements across `A` and `B` combined is **at most `G - 1`** (`G ≥ 1`)! -/
theorem greedy_thin_P2_total_skipped_le (A B : Nat → Nat) (mA mB G : Nat)
    (hG : 1 ≤ G)
    (hA_inc : ∀ i < mA, A i < A (i + 1))
    (hB_inc : ∀ j < mB, B j < B (j + 1))
    (hA_inj : ∀ i1 < mA, ∀ i2 < mA, A (i1 + 1) - A i1 = A (i2 + 1) - A i2 → i1 = i2)
    (hB_inj : ∀ j1 < mB, ∀ j2 < mB, B (j1 + 1) - B j1 = B (j2 + 1) - B j2 → j1 = j2)
    (hAB_disj : ∀ i < mA, ∀ j < mB, A (i + 1) - A i ≠ B (j + 1) - B j) :
    (greedySkippedIndices A mA G).length + (greedySkippedIndices B mB G).length ≤ G - 1 ∧
    (mA + 1) + (mB + 1) ≤
      (greedyThinIndices A mA G).length + (greedyThinIndices B mB G).length + (G - 1) := by
  obtain ⟨hpwA, hprA⟩ := greedySkippedAux_props A mA G hA_inc 0 1 mA (by omega) (by omega)
  obtain ⟨hpwB, hprB⟩ := greedySkippedAux_props B mB G hB_inc 0 1 mB (by omega) (by omega)
  let SA := greedySkippedIndices A mA G
  let SB := greedySkippedIndices B mB G
  have hnd_pw : ∀ (L : List Nat), List.Pairwise (· < ·) L → L.Nodup := by
    intro L h; induction h with
    | nil => exact List.nodup_nil
    | @cons a as hrel _ ih =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
      have := hrel a hm; omega
  have hndA : SA.Nodup := hnd_pw SA hpwA
  have hndB : SB.Nodup := hnd_pw SB hpwB
  let fA : Nat → Nat := fun s => A s - A (s - 1)
  let fB : Nat → Nat := fun t => B t - B (t - 1)
  have hmapA_nd : (SA.map fA).Nodup :=
    E34OE.nodup_map_on fA SA hndA (fun s1 hs1 s2 hs2 heq => by
      have b1 := hprA s1 hs1
      have b2 := hprA s2 hs2
      have e1 : s1 - 1 + 1 = s1 := by omega
      have e2 : s2 - 1 + 1 = s2 := by omega
      have hstep : A ((s1 - 1) + 1) - A (s1 - 1) = A ((s2 - 1) + 1) - A (s2 - 1) := by
        dsimp [fA] at heq; rwa [e1, e2]
      have := hA_inj (s1 - 1) (by omega) (s2 - 1) (by omega) hstep
      omega)
  have hmapB_nd : (SB.map fB).Nodup :=
    E34OE.nodup_map_on fB SB hndB (fun t1 ht1 t2 ht2 heq => by
      have b1 := hprB t1 ht1
      have b2 := hprB t2 ht2
      have e1 : t1 - 1 + 1 = t1 := by omega
      have e2 : t2 - 1 + 1 = t2 := by omega
      have hstep : B ((t1 - 1) + 1) - B (t1 - 1) = B ((t2 - 1) + 1) - B (t2 - 1) := by
        dsimp [fB] at heq; rwa [e1, e2]
      have := hB_inj (t1 - 1) (by omega) (t2 - 1) (by omega) hstep
      omega)
  have hnd_union : (SA.map fA ++ SB.map fB).Nodup := by
    rw [List.nodup_append]
    refine ⟨hmapA_nd, hmapB_nd, fun x hxA y hyB heq => ?_⟩
    rw [List.mem_map] at hxA hyB
    obtain ⟨s, hs, rfl⟩ := hxA
    obtain ⟨t, ht, rfl⟩ := hyB
    have bs := hprA s hs
    have bt := hprB t ht
    have es : s - 1 + 1 = s := by omega
    have et : t - 1 + 1 = t := by omega
    have hstep : A ((s - 1) + 1) - A (s - 1) = B ((t - 1) + 1) - B (t - 1) := by
      dsimp [fA, fB] at heq; rwa [es, et]
    exact hAB_disj (s - 1) (by omega) (t - 1) (by omega) hstep
  have hsub : ∀ d ∈ SA.map fA ++ SB.map fB, d ∈ (List.range (G - 1)).map (· + 1) := by
    intro d hd
    rw [List.mem_append, List.mem_map, List.mem_map] at hd
    rw [List.mem_map]
    rcases hd with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩
    · have bs := hprA s hs
      exact ⟨fA s - 1, List.mem_range.mpr (by dsimp [fA]; omega), by dsimp [fA]; omega⟩
    · have bt := hprB t ht
      exact ⟨fB t - 1, List.mem_range.mpr (by dsimp [fB]; omega), by dsimp [fB]; omega⟩
  have hlen_le := E34OE.length_le_of_nodup_subset hnd_union hsub
  simp only [List.length_append, List.length_map, List.length_range] at hlen_le
  dsimp [SA, SB] at hlen_le
  have hlenA := greedyThin_add_skipped_length A mA G
  have hlenB := greedyThin_add_skipped_length B mB G
  exact ⟨hlen_le, by omega⟩

private theorem countP_sublist_nodup_le (p : Nat → Bool) (f : Nat → Nat) :
    ∀ (I1 I2 : List Nat), I1.Nodup → (∀ x ∈ I1, x ∈ I2) →
      (I1.map f).countP p ≤ (I2.map f).countP p := by
  intro I1 I2 hnd1 hsub
  have hcp_map : ∀ (L : List Nat),
      (L.map f).countP p = (L.filter (fun x => p (f x))).length := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.countP_cons, List.filter_cons, ih]
      cases p (f x) <;> simp
  rw [hcp_map, hcp_map]
  have hnd_f : (I1.filter (fun x => p (f x))).Nodup :=
    List.Nodup.sublist List.filter_sublist hnd1
  apply E34OE.length_le_of_nodup_subset hnd_f
  intro x hx
  rw [List.mem_filter] at hx ⊢
  exact ⟨hsub x hx.1, hx.2⟩

/-- **Subsequence `A' + B'` Collision Monotonicity (`subseq_collisions_mono`):**
    For ANY `Nodup` index subsets `IA1 ⊆ IA2` and `IB1 ⊆ IB2`, additive collisions are monotone:
    `subseqABCollisions A B IA1 IB1 ≤ subseqABCollisions A B IA2 IB2`. -/
theorem subseq_collisions_mono (A B : Nat → Nat) (IA1 IA2 IB1 IB2 : List Nat)
    (hndA : IA1.Nodup) (hsubA : ∀ i ∈ IA1, i ∈ IA2)
    (hndB : IB1.Nodup) (hsubB : ∀ j ∈ IB1, j ∈ IB2) :
    subseqABCollisions A B IA1 IB1 ≤ subseqABCollisions A B IA2 IB2 := by
  let W1 := subseqABSumList A B IA1 IB1
  let W2 := subseqABSumList A B IA2 IB2
  have hlen1 : W1.length = IA1.length * IB1.length :=
    flatMap_const_length IA1 IB1.length _ (fun _ _ => List.length_map _)
  have hlen2 : W2.length = IA2.length * IB2.length :=
    flatMap_const_length IA2 IB2.length _ (fun _ _ => List.length_map _)
  unfold subseqABCollisions
  rw [← hlen1, ← hlen2,
      list_len_sub_eraseDups_eq_sum_excess W1,
      list_len_sub_eraseDups_eq_sum_excess W2]
  have hW_sub : ∀ w ∈ W1.eraseDups, w ∈ W2.eraseDups := by
    intro w hw
    rw [E34TwoAxis.mem_eraseDups_iff] at hw ⊢
    simp only [W1, W2, subseqABSumList, List.mem_flatMap, List.mem_map] at hw ⊢
    obtain ⟨i, hi, j, hj, rfl⟩ := hw
    exact ⟨i, hsubA i hi, j, hsubB j hj, rfl⟩
  have hmult_le : ∀ w, W1.countP (· == w) ≤ W2.countP (· == w) := by
    intro w
    dsimp [W1, W2, subseqABSumList]
    have hcp_fm : ∀ (L : List Nat) (g : Nat → List Nat),
        (L.flatMap g).countP (· == w) = (L.map (fun x => (g x).countP (· == w))).sum := by
      intro L g; induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]
    rw [hcp_fm, hcp_fm]
    have hrow : ∀ i, (IB1.map (fun j => A i + B j)).countP (· == w) ≤
        (IB2.map (fun j => A i + B j)).countP (· == w) :=
      fun i => countP_sublist_nodup_le (· == w) (fun j => A i + B j) IB1 IB2 hndB hsubB
    have hmap_le : ∀ (L : List Nat) (f g : Nat → Nat),
        (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g h; induction L with
      | nil => exact Nat.le_refl 0
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h x List.mem_cons_self)
          (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    exact Nat.le_trans
      (hmap_le IA1 _ _ (fun i _ => hrow i))
      (sum_nodup_sublist_le (fun i => (IB2.map (fun j => A i + B j)).countP (· == w))
        IA1 IA2 hndA hsubA)
  have hmap_le : ∀ (L : List Nat) (f g : Nat → Nat),
      (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
    intro L f g h; induction L with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
  exact Nat.le_trans
    (hmap_le W1.eraseDups _ (fun d => W2.countP (· == d) - 1)
      (fun w _ => by have := hmult_le w; omega))
    (sum_nodup_sublist_le (fun d => W2.countP (· == d) - 1)
      W1.eraseDups W2.eraseDups (E34TwoAxis.eraseDups_nodup W1) hW_sub)

/-- **Master Pure-`(P2)` Greedy Gap-Thinning Theorem (`greedy_gap_thinning`):**
    Combining all four properties for ANY `(P2)` sequence pair `(A, B)` on `0..mA`, `0..mB` and `G ≥ 1`:
    - retains `(mA + 1) + (mB + 1) - (G - 1)` or more points in `IA' ⊆ 0..mA`, `IB' ⊆ 0..mB`;
    - enforces minimum gap `≥ G` on both `A'` and `B'`;
    - injects `A' + B'` collisions into `A + B` collisions (`Coll(A', B') ≤ Coll(A, B)`). -/
theorem greedy_gap_thinning (A B : Nat → Nat) (mA mB G : Nat)
    (hG : 1 ≤ G)
    (hA_inc : ∀ i < mA, A i < A (i + 1))
    (hB_inc : ∀ j < mB, B j < B (j + 1))
    (hA_inj : ∀ i1 < mA, ∀ i2 < mA, A (i1 + 1) - A i1 = A (i2 + 1) - A i2 → i1 = i2)
    (hB_inj : ∀ j1 < mB, ∀ j2 < mB, B (j1 + 1) - B j1 = B (j2 + 1) - B j2 → j1 = j2)
    (hAB_disj : ∀ i < mA, ∀ j < mB, A (i + 1) - A i ≠ B (j + 1) - B j) :
    let IA := greedyThinIndices A mA G
    let IB := greedyThinIndices B mB G
    (mA + 1) + (mB + 1) ≤ IA.length + IB.length + (G - 1) ∧
    (∀ u ∈ IA, ∀ v ∈ IA, u < v → G ≤ A v - A u) ∧
    (∀ u ∈ IB, ∀ v ∈ IB, u < v → G ≤ B v - B u) ∧
    subseqABCollisions A B IA IB ≤
      subseqABCollisions A B (List.range (mA + 1)) (List.range (mB + 1)) := by
  intro IA IB
  have hA_mono : ∀ i < mA, A i ≤ A (i + 1) := fun i hi => Nat.le_of_lt (hA_inc i hi)
  have hB_mono : ∀ j < mB, B j ≤ B (j + 1) := fun j hj => Nat.le_of_lt (hB_inc j hj)
  have hgapA := greedy_thin_min_gap A mA G hA_mono
  have hgapB := greedy_thin_min_gap B mB G hB_mono
  have hskip := greedy_thin_P2_total_skipped_le A B mA mB G hG hA_inc hB_inc hA_inj hB_inj hAB_disj
  have hcoll := subseq_collisions_mono A B IA (List.range (mA + 1)) IB (List.range (mB + 1))
    hgapA.2.1 (fun i hi => List.mem_range.mpr (Nat.lt_succ_of_le (hgapA.2.2.1 i hi)))
    hgapB.2.1 (fun j hj => List.mem_range.mpr (Nat.lt_succ_of_le (hgapB.2.2.1 j hj)))
  exact ⟨hskip.2, hgapA.2.2.2, hgapB.2.2.2, hcoll⟩

/-- **Permutation Wing Short-Difference Extinction via Greedy `G`-Thinning (`thinned_short_diff_bound`):**
    On ANY real permutation `IsPerm n π` with `mA + mB ≤ n` and ANY gap cutoff `G ≥ 1`
    (e.g. `G = ⌊ε m⌋`), greedy `G`-thinning of the left wing `A_i = P(i)` and right wing
    `B_j = T - P(n - j)` deletes at most `G - 1` points across both wings combined, annihilates
    ALL short differences `1 ≤ d < G` (`r_{A'-A'}(d) = r_{B'-B'}(d) = 0`), and bounds
    `subseqABCollisions A B IA IB ≤ asymWingABCollisions n mA mB π` (and `≤ top45ExcessCollisions n π`
    under the `top45` budget)! -/
theorem thinned_short_diff_bound (n mA mB G : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hm : mA + mB ≤ n) (hG : 1 ≤ G) :
    let T := rangeSum π 0 n
    let A : Nat → Nat := fun i => rangeSum π 0 i
    let B : Nat → Nat := fun j => T - rangeSum π 0 (n - j)
    let IA := greedyThinIndices A mA G
    let IB := greedyThinIndices B mB G
    (mA + 1) + (mB + 1) ≤ IA.length + IB.length + (G - 1) ∧
    (∀ d < G, subseqDiffMult A IA d = 0 ∧ subseqDiffMult B IB d = 0) ∧
    subseqABCollisions A B IA IB ≤ asymWingABCollisions n mA mB π := by
  intro T A B IA IB
  have hA_step : ∀ i < mA, A (i + 1) - A i = π i ∧ A i < A (i + 1) := by
    intro i hi
    dsimp [A]
    simp only [rangeSum, Nat.zero_add]
    have hpos := (hp.1 i (by omega)).1
    omega
  have hB_step : ∀ j < mB, B (j + 1) - B j = π (n - 1 - j) ∧ B j < B (j + 1) := by
    intro j hj
    dsimp [B, T]
    have he1 : n - j = (n - (j + 1)) + 1 := by omega
    have he2 : 0 + (n - (j + 1)) = n - 1 - j := by omega
    have hpre : rangeSum π 0 (n - j) = rangeSum π 0 (n - (j + 1)) + π (n - 1 - j) := by
      conv => lhs; rw [he1]
      simp only [rangeSum, he2]
    have hle_n : rangeSum π 0 (n - j) ≤ rangeSum π 0 n := by
      have hsp := E34OE.rangeSum_add π 0 (n - j) j
      have he : n - j + j = n := by omega
      rw [he] at hsp; omega
    have hpos := (hp.1 (n - 1 - j) (by omega)).1
    omega
  have hA_inc : ∀ i < mA, A i < A (i + 1) := fun i hi => (hA_step i hi).2
  have hB_inc : ∀ j < mB, B j < B (j + 1) := fun j hj => (hB_step j hj).2
  have hA_inj : ∀ i1 < mA, ∀ i2 < mA, A (i1 + 1) - A i1 = A (i2 + 1) - A i2 → i1 = i2 := by
    intro i1 hi1 i2 hi2 heq
    rw [(hA_step i1 hi1).1, (hA_step i2 hi2).1] at heq
    exact hp.2.1 i1 i2 (by omega) (by omega) heq
  have hB_inj : ∀ j1 < mB, ∀ j2 < mB, B (j1 + 1) - B j1 = B (j2 + 1) - B j2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 heq
    rw [(hB_step j1 hj1).1, (hB_step j2 hj2).1] at heq
    have := hp.2.1 (n - 1 - j1) (n - 1 - j2) (by omega) (by omega) heq
    omega
  have hAB_disj : ∀ i < mA, ∀ j < mB, A (i + 1) - A i ≠ B (j + 1) - B j := by
    intro i hi j hj heq
    rw [(hA_step i hi).1, (hB_step j hj).1] at heq
    have := hp.2.1 i (n - 1 - j) (by omega) (by omega) heq
    omega
  have hmain := greedy_gap_thinning A B mA mB G hG hA_inc hB_inc hA_inj hB_inj hAB_disj
  have hA_mono : ∀ i < mA, A i ≤ A (i + 1) := fun i hi => Nat.le_of_lt (hA_inc i hi)
  have hB_mono : ∀ j < mB, B j ≤ B (j + 1) := fun j hj => Nat.le_of_lt (hB_inc j hj)
  have heq_asym : subseqABCollisions A B (List.range (mA + 1)) (List.range (mB + 1)) =
      asymWingABCollisions n mA mB π := by
    unfold subseqABCollisions asymWingABCollisions subseqABSumList asymWingABSumList
    simp only [List.length_range]
    rfl
  refine ⟨hmain.1, fun d hd => ⟨greedy_thin_eliminates_small_diffs A mA G d hA_mono hd,
    greedy_thin_eliminates_small_diffs B mB G d hB_mono hd⟩, ?_⟩
  rw [← heq_asym]
  exact hmain.2.2.2

end E34Top45Wing

-- Axiom audits: every public theorem must use only standard Lean axioms
-- (`[propext, Classical.choice, Quot.sound]`, or empty).
#print axioms E34Top45Wing.perm_total_two_mul
#print axioms E34Top45Wing.perm_total_eq_div
#print axioms E34Top45Wing.asym_wing_prefix_sum_lower_bound
#print axioms E34Top45Wing.topQuarter_asym_wing_radius_cap
#print axioms E34Top45Wing.topQuarter_wing_radius_cap
#print axioms E34Top45Wing.topQuarter_wing_radius_cap_rangeSum
#print axioms E34Top45Wing.topQuarter_alpha_sq_one_eighth_impossible
#print axioms E34Top45Wing.topQuarterExcess_le_top45Excess
#print axioms E34Top45Wing.top45_asym_wing_radius_cap
#print axioms E34Top45Wing.top45_sym_wing_radius_cap
#print axioms E34Top45Wing.asymWingABCollisions_le_top45Excess
#print axioms E34Top45Wing.asym_top45_parametric_transfer
#print axioms E34Top45Wing.asym_top45_breaks_7_16
#print axioms E34Top45Wing.prefixSums_getD_eq_sumL_take
#print axioms E34Top45Wing.h_topQuarter_frontier
#print axioms E34Top45Wing.floorAbove716_topQuarter_all_asym_lt_one_sixteenth
#print axioms E34Top45Wing.floorAbove716_topQuarter_vs_top45_cert
#print axioms E34Top45Wing.greedyThin_add_skipped_length
#print axioms E34Top45Wing.greedy_thin_min_gap
#print axioms E34Top45Wing.greedy_thin_eliminates_small_diffs
#print axioms E34Top45Wing.greedy_thin_P2_total_skipped_le
#print axioms E34Top45Wing.subseq_collisions_mono
#print axioms E34Top45Wing.greedy_gap_thinning
#print axioms E34Top45Wing.thinned_short_diff_bound

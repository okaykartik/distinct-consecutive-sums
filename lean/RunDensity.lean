/-
# RunDensity.lean: the runs of an arrangement in a window number at most its shape's density

Core Lean 4 only: no Mathlib, no `sorry`, no `native_decide`.  Imports `StairCeiling` (and through it `OEUpper`), so
S(π) and the overlap `ov` are the ones of those files.  Build (with `LEAN_PATH` set to this folder):

    lean -o OEUpper.olean OEUpper.lean
    lean -o StairCeiling.olean StairCeiling.lean      -- about a minute
    lean RunDensity.lean                              -- a few seconds

This is the step `StairCeiling.lean` left open: from the inequality S ≤ Σ min(targets, runs) to a shape.

The setting.  π is any arrangement of positive values.  Its prefix sums are put into classes.  A class has one
parity, lies in a stretch [g, g + L·σ) of the prefix-sum axis, and its members are at least σ apart.  (For a piece of
an arrangement, take every second prefix sum: the members are apart by the sums of two neighbouring values, so σ is
the least such sum; a piece in pairs of one sum has σ equal to that sum.)

  `slots_le_band`   the packing step: pairs of slots that can hold two points with difference in [x1, x2) fill
                    disjoint rectangles of σ·σ' lattice points inside the band x1 − (σ + σ') < v − u < x2 + (σ + σ')
  `runs_density`    the runs with sum in [x1, x2) and parity k number at most Σ over the pairs of classes whose
                    colours give k of ⌊band / (σ·σ')⌋
  `band_eq_ov`, `band_le_window`   the band is Σ ov(x) over the widened window, which is Σ ov(x) over the window
                    itself plus at most 2(σ + σ')·min(m, m'): the main term is the density of `StairCeiling.lean`
                    (overlap over the product of the separations) summed over the window
  `slot_ceiling`    for any list of windows: S(π) ≤ (possible sums outside the windows) + Σ over the windows of the
                    bound of `runs_density`

So for every arrangement the count is at most the ceiling of its own classes, with an error of at most
2(1/σ + 1/σ')·min(m, m') for each pair of classes and each window.

Not in Lean:
  * the evaluation of the bound for a family of designs as a formula in n.  For the staircases built from snakes
    the bound, with the windows where the density is below one run a target, is ceiling·n² + c·n with c = 4.75,
    2.72, 4.80 for 1, 2, 4 steps at n = 256 to 2048 (`synthesis/run_density_check.py`); that it is ceiling·n² + O(n)
    for every n is an argument (the stretches and separations of the design are those of the shape up to O(n)),
    not derived line by line;
  * anything about a limit in the number of steps.
-/
import StairCeiling

set_option autoImplicit false

namespace E34Gap

open E34OE E34Stair

/-! ## Sums -/

theorem ifp {c : Prop} [Decidable c] (h : c) (a b : Nat) : (if c then a else b) = a := by simp [h]
theorem ifn {c : Prop} [Decidable c] (h : ¬ c) (a b : Nat) : (if c then a else b) = b := by simp [h]

theorem sumTo_mono (f g : Nat → Nat) : ∀ N, (∀ j, j < N → f j ≤ g j) → sumTo f N ≤ sumTo g N
  | 0, _ => Nat.le_refl _
  | N + 1, h => by
    have ih := sumTo_mono f g N (fun j hj => h j (by omega))
    have := h N (by omega)
    simp only [sumTo]; omega

theorem sumTo_const (c : Nat) : ∀ N, sumTo (fun _ => c) N = N * c
  | 0 => by simp [sumTo]
  | N + 1 => by
    have ih := sumTo_const c N
    simp only [sumTo, ih, Nat.add_mul]; omega

theorem sumTo_zero (f : Nat → Nat) (N : Nat) (h : ∀ j, j < N → f j = 0) : sumTo f N = 0 := by
  have := sumTo_congr (fun _ => 0) f N h
  rw [this, sumTo_const]; omega

theorem sumTo_scale (c : Nat) (f : Nat → Nat) : ∀ N, sumTo (fun j => c * f j) N = c * sumTo f N
  | 0 => by simp [sumTo]
  | N + 1 => by
    have ih := sumTo_scale c f N
    simp only [sumTo, ih, Nat.mul_add]

theorem sumTo_split (f : Nat → Nat) (a : Nat) : ∀ b, sumTo f (a + b) = sumTo f a + sumTo (fun i => f (a + i)) b
  | 0 => by simp [sumTo]
  | b + 1 => by
    have ih := sumTo_split f a b
    have e : a + (b + 1) = (a + b) + 1 := by omega
    rw [e]; simp only [sumTo, ih]; omega

/-- a sum over L·σ terms, block by block -/
theorem sumTo_block (f : Nat → Nat) (σ : Nat) :
    ∀ L, sumTo f (L * σ) = sumTo (fun t => sumTo (fun i => f (t * σ + i)) σ) L
  | 0 => by simp [sumTo]
  | L + 1 => by
    have ih := sumTo_block f σ L
    have e : (L + 1) * σ = L * σ + σ := by rw [Nat.add_mul]; omega
    rw [e, sumTo_split, ih]; simp only [sumTo]

theorem sumTo_comm (f : Nat → Nat → Nat) (N : Nat) :
    ∀ M, sumTo (fun m => sumTo (fun u => f m u) N) M = sumTo (fun u => sumTo (fun m => f m u) M) N
  | 0 => by
    simp only [sumTo]
    exact (sumTo_zero _ N (fun _ _ => rfl)).symm
  | M + 1 => by
    have ih := sumTo_comm f N M
    simp only [sumTo, ih]
    exact sumTo_add _ _ N

theorem sumTo_single (c k : Nat) : ∀ M, k < M → sumTo (fun m => if m = k then c else 0) M = c := by
  intro M hk
  have h := sumTo_bump (fun _ => 0) (fun m => if m = k then c else 0) k c (fun j => by simp) M hk
  rw [h, sumTo_const]; omega

theorem sumTo_restrict (f : Nat → Nat) (L : Nat) :
    ∀ T, L ≤ T → sumTo (fun t => if t < L then f t else 0) T = sumTo f L
  | 0, h => by
    have : L = 0 := by omega
    subst this; rfl
  | T + 1, h => by
    by_cases hL : L ≤ T
    · have ih := sumTo_restrict f L T hL
      have : ¬ T < L := by omega
      simp only [sumTo, ih, this, ite_false]; omega
    · have hLT : L = T + 1 := by omega
      subst hLT
      have e : sumTo (fun t => if t < T + 1 then f t else 0) T = sumTo f T :=
        sumTo_congr f _ T (fun j hj => by
          have : j < T + 1 := by omega
          simp [this])
      simp only [sumTo, e]; simp

/-- If φ sends the indices below N to different indices below M, a sum over the first is at most a sum over the
    second, term by term. -/
theorem inj_sum (φ : Nat → Nat) (N M : Nat) (hφ : ∀ u, u < N → φ u < M)
    (hinj : ∀ u u', u < N → u' < N → φ u = φ u' → u = u') (H G : Nat → Nat)
    (hHG : ∀ u, u < N → H u ≤ G (φ u)) : sumTo H N ≤ sumTo G M := by
  have one : ∀ m, ∀ N', N' ≤ N → sumTo (fun u => if φ u = m then H u else 0) N' ≤ G m := by
    intro m N'
    induction N' with
    | zero => intro _; simp [sumTo]
    | succ N' ih =>
      intro hN
      by_cases hm : φ N' = m
      · have z : sumTo (fun u => if φ u = m then H u else 0) N' = 0 :=
          sumTo_zero _ N' (fun j hj => by
            have hne : ¬ φ j = m := by
              intro e
              have := hinj j N' (by omega) (by omega) (e.trans hm.symm)
              omega
            simp [hne])
        have := hHG N' (by omega)
        simp only [sumTo, z, hm, ite_true]; rw [hm] at this; omega
      · have := ih (by omega)
        simp only [sumTo, hm, ite_false]; omega
  have e1 : sumTo H N = sumTo (fun u => sumTo (fun m => if m = φ u then H u else 0) M) N :=
    sumTo_congr _ _ N (fun u hu => (sumTo_single (H u) (φ u) M (hφ u hu)).symm)
  rw [e1, ← sumTo_comm (fun m u => if m = φ u then H u else 0) N M]
  apply sumTo_mono
  intro m _
  have h := one m N (Nat.le_refl _)
  have e2 : sumTo (fun u => if m = φ u then H u else 0) N = sumTo (fun u => if φ u = m then H u else 0) N :=
    sumTo_congr _ _ N (fun u _ => by
      by_cases h : φ u = m
      · simp [h]
      · have h' : ¬ m = φ u := fun e => h e.symm
        simp [h, h'])
  rw [e2]; exact h

/-! ## The packing step

Two stretches of the prefix-sum axis, [g, g + L·σ) cut into L slots of length σ and [g', g' + L'·σ') cut into L'
slots of length σ'.  A pair of slots is `near` when a point of the first and a point of the second can differ by a
number of the window [x1, x2).  Each such pair of slots is a rectangle of σ·σ' lattice points, the rectangles are
disjoint, and all of them lie in the band x1 − (σ + σ') < v − u < x2 + (σ + σ'). -/

/-- slot t of the first stretch and slot t' of the second can hold points whose difference is in [x1, x2) -/
def near (g σ g' σ' x1 x2 t t' : Nat) : Prop :=
  g + t * σ + x1 < g' + t' * σ' + σ' ∧ g' + t' * σ' < g + t * σ + x2 + σ

instance (g σ g' σ' x1 x2 t t' : Nat) : Decidable (near g σ g' σ' x1 x2 t t') := by
  unfold near; exact inferInstance

/-- the lattice points (u, v), u in [g, g + m), v in [g', g' + m'), with x1 − w < v − u < x2 + w -/
def band (g m g' m' w x1 x2 : Nat) : Nat :=
  sumTo (fun a => sumTo (fun b => if g + a + x1 < g' + b + w ∧ g' + b < g + a + x2 + w then 1 else 0) m') m

theorem slots_le_band (g σ L g' σ' L' x1 x2 : Nat) :
    σ * σ' * sumTo (fun t => sumTo (fun t' => if near g σ g' σ' x1 x2 t t' then 1 else 0) L') L ≤
      band g (L * σ) g' (L' * σ') (σ + σ') x1 x2 := by
  unfold band
  rw [sumTo_block _ σ L, ← sumTo_scale]
  apply sumTo_mono
  intro t _
  -- for every point a = t·σ + i of slot t, the row of a holds σ' lattice points for each near slot t'
  have row : ∀ i, i < σ →
      σ' * sumTo (fun t' => if near g σ g' σ' x1 x2 t t' then 1 else 0) L' ≤
        sumTo (fun b => if g + (t * σ + i) + x1 < g' + b + (σ + σ') ∧ g' + b < g + (t * σ + i) + x2 + (σ + σ')
          then 1 else 0) (L' * σ') := by
    intro i hi
    rw [sumTo_block _ σ' L', ← sumTo_scale]
    apply sumTo_mono
    intro t' _
    by_cases hn : near g σ g' σ' x1 x2 t t'
    · have hc : sumTo (fun j => if g + (t * σ + i) + x1 < g' + (t' * σ' + j) + (σ + σ') ∧
          g' + (t' * σ' + j) < g + (t * σ + i) + x2 + (σ + σ') then 1 else 0) σ' = sumTo (fun _ => 1) σ' :=
        sumTo_congr _ _ σ' (fun j hj => by
          obtain ⟨h1, h2⟩ := hn
          have : g + (t * σ + i) + x1 < g' + (t' * σ' + j) + (σ + σ') ∧
              g' + (t' * σ' + j) < g + (t * σ + i) + x2 + (σ + σ') := by omega
          simp [this])
      rw [hc, sumTo_const]; simp [hn]
    · simp [hn]
  have hsum := sumTo_mono (fun _ => σ' * sumTo (fun t' => if near g σ g' σ' x1 x2 t t' then 1 else 0) L') _ σ row
  rw [sumTo_const] at hsum
  rw [Nat.mul_assoc]
  exact hsum

/-! ## Classes of prefix sums

A class is a set of prefix sums of one parity that lie in a stretch [g, g + L·σ) and are at least σ apart. -/

structure Cls where
  g : Nat
  σ : Nat
  L : Nat
  col : Nat

/-- the prefix sum before position i -/
abbrev pre (π : Nat → Nat) (i : Nat) : Nat := rangeSum π 0 i

theorem pre_succ (π : Nat → Nat) (k : Nat) : pre π (k + 1) = pre π k + π k := by
  simp [pre, rangeSum]

theorem pre_lt (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) (i : Nat) :
    ∀ j, i < j → j ≤ n → pre π i < pre π j := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro hij hj
    have hp := hpos j (by omega)
    rw [pre_succ]
    by_cases h : i < j
    · have := ih h (by omega); omega
    · have : i = j := by omega
      subst this; omega

/-- the slot of the stretch that holds y -/
def slot (c : Cls) (y : Nat) : Nat := (y - c.g) / c.σ

theorem slot_spec (c : Cls) (y : Nat) (hσ : 1 ≤ c.σ) (h1 : c.g ≤ y) (h2 : y < c.g + c.L * c.σ) :
    slot c y < c.L ∧ c.g + slot c y * c.σ ≤ y ∧ y < c.g + slot c y * c.σ + c.σ := by
  unfold slot
  have hd := Nat.div_add_mod (y - c.g) c.σ
  have hm := Nat.mod_lt (y - c.g) (by omega : 0 < c.σ)
  have hc := Nat.mul_comm c.σ ((y - c.g) / c.σ)
  refine ⟨?_, by omega, by omega⟩
  apply Nat.lt_of_not_le
  intro hle
  have := Nat.mul_le_mul_right c.σ hle
  omega

theorem decode (c s T : Nat) (h : s < T) : (c * T + s) / T = c ∧ (c * T + s) % T = s := by
  have h1 : (c * T + s) / T = c :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have h2 := Nat.div_add_mod (c * T + s) T
  rw [h1, Nat.mul_comm T c] at h2
  exact ⟨h1, by omega⟩

/-- the number of a prefix sum: its class and its slot -/
def code (T : Nat) (cls : Nat → Cls) (cl : Nat → Nat) (π : Nat → Nat) (i : Nat) : Nat :=
  cl i * T + slot (cls (cl i)) (pre π i)

/-- 1 when slot t of class a and slot t' of class b are near and the colours give the parity k -/
def nk (cls : Nat → Cls) (x1 x2 k a t b t' : Nat) : Nat :=
  if t < (cls a).L then
    if t' < (cls b).L then
      if ((cls a).col + (cls b).col) % 2 = k ∧ near (cls a).g (cls a).σ (cls b).g (cls b).σ x1 x2 t t' then 1 else 0
    else 0
  else 0

/-- what the pair of classes a, b can add to the runs with sum in [x1, x2) and parity k: the lattice points of the
    band over the product of the two separations -/
def pairDens (cls : Nat → Cls) (x1 x2 k a b : Nat) : Nat :=
  if ((cls a).col + (cls b).col) % 2 = k then
    band (cls a).g ((cls a).L * (cls a).σ) (cls b).g ((cls b).L * (cls b).σ) ((cls a).σ + (cls b).σ) x1 x2 /
      ((cls a).σ * (cls b).σ)
  else 0

theorem countP_range (p : Nat → Bool) : ∀ N, (List.range N).countP p = sumTo (fun d => if p d then 1 else 0) N
  | 0 => rfl
  | N + 1 => by
    have ih := countP_range p N
    rw [List.range_succ, List.countP_append, ih]
    simp only [sumTo, List.countP_cons, List.countP_nil]
    cases p N <;> simp

theorem slots_le_pairDens (cls : Nat → Cls) (x1 x2 k a b T : Nat) (ha : 1 ≤ (cls a).σ ∧ (cls a).L ≤ T)
    (hb : 1 ≤ (cls b).σ ∧ (cls b).L ≤ T) :
    sumTo (fun t => sumTo (fun t' => nk cls x1 x2 k a t b t') T) T ≤ pairDens cls x1 x2 k a b := by
  have e1 : sumTo (fun t => sumTo (fun t' => nk cls x1 x2 k a t b t') T) T =
      sumTo (fun t => sumTo (fun t' =>
        if ((cls a).col + (cls b).col) % 2 = k ∧ near (cls a).g (cls a).σ (cls b).g (cls b).σ x1 x2 t t' then 1 else 0)
        (cls b).L) (cls a).L := by
    rw [← sumTo_restrict _ (cls a).L T ha.2]
    apply sumTo_congr
    intro t _
    by_cases ht : t < (cls a).L
    · simp only [ht, ite_true]
      rw [← sumTo_restrict _ (cls b).L T hb.2]
      apply sumTo_congr
      intro t' _
      simp [nk, ht]
    · simp only [ht, ite_false]
      exact sumTo_zero _ T (fun t' _ => by simp [nk, ht])
  rw [e1]
  unfold pairDens
  by_cases hk : ((cls a).col + (cls b).col) % 2 = k
  · simp only [hk, true_and, ite_true]
    have hpos : 0 < (cls a).σ * (cls b).σ := Nat.mul_pos (by omega) (by omega)
    rw [Nat.le_div_iff_mul_le hpos, Nat.mul_comm]
    exact slots_le_band _ _ _ _ _ _ _ _
  · simp only [hk, false_and, ite_false]
    have z : sumTo (fun t => sumTo (fun _ => 0) (cls b).L) (cls a).L = 0 :=
      sumTo_zero _ _ (fun t _ => sumTo_zero _ _ (fun _ _ => rfl))
    omega

/-- over all slots of all classes, the slots near slot m (both numbered as `code` numbers them) -/
def gsum (cls : Nat → Cls) (x1 x2 k C T m : Nat) : Nat :=
  sumTo (fun m' => nk cls x1 x2 k (m / T) (m % T) (m' / T) (m' % T)) (C * T)

theorem gsum_le (cls : Nat → Cls) (x1 x2 k C T : Nat) (hσ : ∀ c, c < C → 1 ≤ (cls c).σ ∧ (cls c).L ≤ T) :
    sumTo (gsum cls x1 x2 k C T) (C * T) ≤ sumTo (fun a => sumTo (fun b => pairDens cls x1 x2 k a b) C) C := by
  rw [sumTo_block _ T C]
  apply sumTo_mono
  intro a ha
  have eG : ∀ t, t < T → gsum cls x1 x2 k C T (a * T + t) =
      sumTo (fun b => sumTo (fun t' => nk cls x1 x2 k a t b t') T) C := by
    intro t ht
    have d := decode a t T ht
    unfold gsum
    rw [d.1, d.2, sumTo_block _ T C]
    apply sumTo_congr
    intro b _
    apply sumTo_congr
    intro t' ht'
    have d' := decode b t' T ht'
    rw [d'.1, d'.2]
  have e := sumTo_congr (fun t => sumTo (fun b => sumTo (fun t' => nk cls x1 x2 k a t b t') T) C)
    (fun t => gsum cls x1 x2 k C T (a * T + t)) T eG
  rw [e, sumTo_comm (fun t b => sumTo (fun t' => nk cls x1 x2 k a t b t') T) C T]
  apply sumTo_mono
  intro b hb
  exact slots_le_pairDens cls x1 x2 k a b T (hσ a ha) (hσ b hb)

/-- **The density of runs.**  Let the prefix sums of an arrangement of positive values be put into classes, each
    class of one parity, inside its stretch [g, g + L·σ) and with its members at least σ apart.  Then the runs with
    sum in [x1, x2) and parity k number at most the sum, over the ordered pairs of classes whose colours give k, of
    (lattice points of the two stretches with difference in the window widened by σ + σ') / (σ·σ'). -/
theorem runs_density (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i)
    (C T : Nat) (cls : Nat → Cls) (cl : Nat → Nat)
    (hσ : ∀ c, c < C → 1 ≤ (cls c).σ ∧ (cls c).L ≤ T)
    (hin : ∀ i, i ≤ n → cl i < C ∧ (cls (cl i)).g ≤ pre π i ∧
      pre π i < (cls (cl i)).g + (cls (cl i)).L * (cls (cl i)).σ ∧ pre π i % 2 = (cls (cl i)).col % 2)
    (hsep : ∀ i j, i ≤ n → j ≤ n → cl i = cl j → pre π i < pre π j → pre π i + (cls (cl i)).σ ≤ pre π j)
    (x1 x2 k : Nat) :
    (allConsecSums n π).countP (fun s => decide (x1 ≤ s ∧ s < x2 ∧ s % 2 = k)) ≤
      sumTo (fun a => sumTo (fun b => pairDens cls x1 x2 k a b) C) C := by
  -- the slot of every prefix sum
  have spec : ∀ i, i ≤ n → slot (cls (cl i)) (pre π i) < (cls (cl i)).L ∧
      (cls (cl i)).g + slot (cls (cl i)) (pre π i) * (cls (cl i)).σ ≤ pre π i ∧
      pre π i < (cls (cl i)).g + slot (cls (cl i)) (pre π i) * (cls (cl i)).σ + (cls (cl i)).σ := by
    intro i hi
    obtain ⟨hc, h1, h2, _⟩ := hin i hi
    exact slot_spec _ _ (hσ _ hc).1 h1 h2
  have slotT : ∀ i, i ≤ n → slot (cls (cl i)) (pre π i) < T := by
    intro i hi
    have := (spec i hi).1
    have := (hσ _ (hin i hi).1).2
    omega
  have dec : ∀ i, i ≤ n → code T cls cl π i / T = cl i ∧ code T cls cl π i % T = slot (cls (cl i)) (pre π i) :=
    fun i hi => decode (cl i) _ T (slotT i hi)
  have codeLt : ∀ i, i ≤ n → code T cls cl π i < C * T := by
    intro i hi
    have h1 := slotT i hi
    have h2 := Nat.mul_le_mul_right T (show cl i + 1 ≤ C from (hin i hi).1)
    rw [Nat.add_mul, Nat.one_mul] at h2
    unfold code; omega
  have codeInj : ∀ i j, i ≤ n → j ≤ n → code T cls cl π i = code T cls cl π j → i = j := by
    intro i j hi hj h
    have hcl : cl i = cl j := by
      have := congrArg (· / T) h
      simp only [(dec i hi).1, (dec j hj).1] at this
      exact this
    have hs : slot (cls (cl i)) (pre π i) = slot (cls (cl j)) (pre π j) := by
      have := congrArg (· % T) h
      simp only [(dec i hi).2, (dec j hj).2] at this
      exact this
    have si := spec i hi
    have sj := spec j hj
    rw [← hs, ← hcl] at sj
    rcases Nat.lt_trichotomy (pre π i) (pre π j) with hlt | heq | hgt
    · have := hsep i j hi hj hcl hlt
      omega
    · apply Classical.byContradiction
      intro hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h1
      · have := pre_lt n π hpos i j h1 hj; omega
      · have := pre_lt n π hpos j i h1 hi; omega
    · have := hsep j i hj hi hcl.symm hgt
      rw [← hcl] at this
      omega
  rw [countP_all]
  refine Nat.le_trans ?_ (gsum_le cls x1 x2 k C T hσ)
  apply inj_sum (code T cls cl π) n (C * T) (fun u hu => codeLt u (by omega))
    (fun u u' hu hu' h => codeInj u u' (by omega) (by omega) h)
  intro u hu
  rw [countP_range]
  unfold gsum
  apply inj_sum (fun d => code T cls cl π (u + d + 1)) (n - u) (C * T) (fun d hd => codeLt _ (by omega))
    (fun d d' hd hd' h => by
      have := codeInj (u + d + 1) (u + d' + 1) (by omega) (by omega) h
      omega)
  intro d hd
  by_cases hq : decide (x1 ≤ segSum π u (u + d) ∧ segSum π u (u + d) < x2 ∧ segSum π u (u + d) % 2 = k) = true
  · have hq' := of_decide_eq_true hq
    have hseg : pre π (u + d + 1) = pre π u + segSum π u (u + d) := seg_eq π u d
    have su := spec u (by omega)
    have se := spec (u + d + 1) (by omega)
    have pu := (hin u (by omega)).2.2.2
    have pe := (hin (u + d + 1) (by omega)).2.2.2
    rw [(dec u (by omega)).1, (dec u (by omega)).2, (dec (u + d + 1) (by omega)).1, (dec (u + d + 1) (by omega)).2]
    have hnear : near (cls (cl u)).g (cls (cl u)).σ (cls (cl (u + d + 1))).g (cls (cl (u + d + 1))).σ x1 x2
        (slot (cls (cl u)) (pre π u)) (slot (cls (cl (u + d + 1))) (pre π (u + d + 1))) := by
      unfold near; omega
    have hcol : ((cls (cl u)).col + (cls (cl (u + d + 1))).col) % 2 = k := by omega
    simp [hq, nk, su.1, se.1, hnear, hcol]
  · simp [hq]

/-! ## The ceiling of an arrangement with classes

Choose any windows (x1, x2, k): sums in [x1, x2) of parity k.  The sums in a chosen window are counted by their runs,
all other sums by their targets. -/

/-- the sum s lies in one of the windows -/
def inWindows (rs : List (Nat × Nat × Nat)) (s : Nat) : Bool :=
  rs.any fun r => decide (r.1 ≤ s ∧ s < r.2.1 ∧ s % 2 = r.2.2)

theorem countP_or_le (p q : Nat → Bool) : ∀ l : List Nat,
    l.countP (fun s => p s || q s) ≤ l.countP p + l.countP q
  | [] => by simp
  | a :: l => by
    have ih := countP_or_le p q l
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem countP_windows_le (l : List Nat) : ∀ rs : List (Nat × Nat × Nat),
    l.countP (inWindows rs) ≤
      (rs.map fun r => l.countP (fun s => decide (r.1 ≤ s ∧ s < r.2.1 ∧ s % 2 = r.2.2))).sum
  | [] => by simp [inWindows]
  | r :: rs => by
    have ih := countP_windows_le l rs
    have h := countP_or_le (fun s => decide (r.1 ≤ s ∧ s < r.2.1 ∧ s % 2 = r.2.2)) (inWindows rs) l
    have e : (fun s => inWindows (r :: rs) s) =
        (fun s => decide (r.1 ≤ s ∧ s < r.2.1 ∧ s % 2 = r.2.2) || inWindows rs s) := by
      funext s; simp [inWindows]
    show l.countP (fun s => inWindows (r :: rs) s) ≤ _
    rw [e]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_le (f g : Nat × Nat × Nat → Nat) : ∀ rs : List (Nat × Nat × Nat),
    (∀ r, r ∈ rs → f r ≤ g r) → (rs.map f).sum ≤ (rs.map g).sum
  | [], _ => by simp
  | r :: rs, h => by
    have ih := sum_map_le f g rs (fun x hx => h x (List.mem_cons_of_mem r hx))
    have := h r List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]; omega

/-- **The ceiling of an arrangement with classes.**  With the classes of `runs_density` and any list of windows:
    S(π) ≤ (possible sums outside the windows) + Σ over the windows of the density bound of the window. -/
theorem slot_ceiling (n : Nat) (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i)
    (C T : Nat) (cls : Nat → Cls) (cl : Nat → Nat)
    (hσ : ∀ c, c < C → 1 ≤ (cls c).σ ∧ (cls c).L ≤ T)
    (hin : ∀ i, i ≤ n → cl i < C ∧ (cls (cl i)).g ≤ pre π i ∧
      pre π i < (cls (cl i)).g + (cls (cl i)).L * (cls (cl i)).σ ∧ pre π i % 2 = (cls (cl i)).col % 2)
    (hsep : ∀ i j, i ≤ n → j ≤ n → cl i = cl j → pre π i < pre π j → pre π i + (cls (cl i)).σ ≤ pre π j)
    (rs : List (Nat × Nat × Nat)) :
    distinctSumCount n π ≤
      (targets (rangeSum π 0 n)).countP (fun s => !inWindows rs s) +
      (rs.map fun r => sumTo (fun a => sumTo (fun b => pairDens cls r.1 r.2.1 r.2.2 a b) C) C).sum := by
  have h := ceiling_bound n π hpos (fun s => !inWindows rs s)
  have e : (fun s => !(fun s => !inWindows rs s) s) = inWindows rs := by
    funext s; simp
  rw [e] at h
  have h1 := countP_windows_le (allConsecSums n π) rs
  have h2 := sum_map_le
    (fun r => (allConsecSums n π).countP (fun s => decide (r.1 ≤ s ∧ s < r.2.1 ∧ s % 2 = r.2.2)))
    (fun r => sumTo (fun a => sumTo (fun b => pairDens cls r.1 r.2.1 r.2.2 a b) C) C) rs
    (fun r _ => runs_density n π hpos C T cls cl hσ hin hsep r.1 r.2.1 r.2.2)
  omega

/-! ## The band is the overlap of `StairCeiling.lean`, summed over the window

`ov g m g' m' x` is the number of points u of [g, g + m) with u + x in [g', g' + m'): the lattice points of the two
stretches with difference exactly x.  So the band is Σ ov(x) over x1 − w < x < x2 + w, which is Σ ov(x) over the
window itself plus at most 2w·min(m, m'). -/

theorem count_interval (lo hi : Nat) : ∀ m, sumTo (fun a => if lo ≤ a ∧ a < hi then 1 else 0) m = min hi m - lo
  | 0 => by simp [sumTo]
  | m + 1 => by
    have ih := count_interval lo hi m
    simp only [sumTo, ih]
    by_cases h : lo ≤ m ∧ m < hi
    · simp only [h, and_self, ite_true]; omega
    · simp only [h, ite_false]; omega

theorem ov_count (g m g' m' x : Nat) :
    sumTo (fun a => if g' ≤ g + a + x ∧ g + a + x < g' + m' then 1 else 0) m = ov g m g' m' x := by
  have e : sumTo (fun a => if g' ≤ g + a + x ∧ g + a + x < g' + m' then 1 else 0) m =
      sumTo (fun a => if g' - (g + x) ≤ a ∧ a < g' + m' - (g + x) then 1 else 0) m :=
    sumTo_congr _ _ m (fun a _ => by
      by_cases h : g' ≤ g + a + x ∧ g + a + x < g' + m'
      · have h' : g' - (g + x) ≤ a ∧ a < g' + m' - (g + x) := by omega
        rw [ifp h, ifp h']
      · have h' : ¬ (g' - (g + x) ≤ a ∧ a < g' + m' - (g + x)) := by omega
        rw [ifn h, ifn h'])
  rw [e, count_interval]
  unfold ov; omega

theorem ov_le (g m g' m' x : Nat) : ov g m g' m' x ≤ m ∧ ov g m g' m' x ≤ m' := by
  unfold ov; omega

/-- For a window that starts at w or later, the band is the overlap summed over the widened window. -/
theorem band_eq_ov (g m g' m' w x1 x2 : Nat) (hw : w ≤ x1) :
    band g m g' m' w x1 x2 =
      sumTo (fun x => if x1 < x + w ∧ x < x2 + w then ov g m g' m' x else 0) (x2 + w) := by
  have e1 : sumTo (fun x => if x1 < x + w ∧ x < x2 + w then ov g m g' m' x else 0) (x2 + w) =
      sumTo (fun x => sumTo (fun a =>
        if (x1 < x + w ∧ x < x2 + w) ∧ g' ≤ g + a + x ∧ g + a + x < g' + m' then 1 else 0) m) (x2 + w) :=
    sumTo_congr _ _ (x2 + w) (fun x _ => by
      by_cases h : x1 < x + w ∧ x < x2 + w
      · simp only [h, and_self, true_and, ite_true]; exact (ov_count g m g' m' x).symm
      · simp only [h, false_and, ite_false]; exact (sumTo_zero _ m (fun _ _ => rfl)).symm)
  rw [e1, sumTo_comm (fun x a =>
    if (x1 < x + w ∧ x < x2 + w) ∧ g' ≤ g + a + x ∧ g + a + x < g' + m' then 1 else 0) m (x2 + w)]
  unfold band
  apply sumTo_congr
  intro a _
  have l : sumTo (fun b => if g + a + x1 < g' + b + w ∧ g' + b < g + a + x2 + w then 1 else 0) m' =
      sumTo (fun b => if g + a + x1 + 1 - (g' + w) ≤ b ∧ b < g + a + x2 + w - g' then 1 else 0) m' :=
    sumTo_congr _ _ m' (fun b _ => by
      by_cases h : g + a + x1 < g' + b + w ∧ g' + b < g + a + x2 + w
      · have h' : g + a + x1 + 1 - (g' + w) ≤ b ∧ b < g + a + x2 + w - g' := by omega
        rw [ifp h, ifp h']
      · have h' : ¬ (g + a + x1 + 1 - (g' + w) ≤ b ∧ b < g + a + x2 + w - g') := by omega
        rw [ifn h, ifn h'])
  have r : sumTo (fun x => if (x1 < x + w ∧ x < x2 + w) ∧ g' ≤ g + a + x ∧ g + a + x < g' + m' then 1 else 0)
      (x2 + w) =
      sumTo (fun x => if max (x1 + 1 - w) (g' - (g + a)) ≤ x ∧ x < min (x2 + w) (g' + m' - (g + a)) then 1 else 0)
        (x2 + w) :=
    sumTo_congr _ _ (x2 + w) (fun x _ => by
      by_cases h : (x1 < x + w ∧ x < x2 + w) ∧ g' ≤ g + a + x ∧ g + a + x < g' + m'
      · have h' : max (x1 + 1 - w) (g' - (g + a)) ≤ x ∧ x < min (x2 + w) (g' + m' - (g + a)) := by omega
        rw [ifp h, ifp h']
      · have h' : ¬ (max (x1 + 1 - w) (g' - (g + a)) ≤ x ∧ x < min (x2 + w) (g' + m' - (g + a))) := by omega
        rw [ifn h, ifn h'])
  rw [l, r, count_interval, count_interval]
  omega

/-- the band is at most the overlap summed over the window itself, plus 2w·min(m, m') -/
theorem band_le_window (g m g' m' w x1 x2 : Nat) (hw : w ≤ x1) :
    band g m g' m' w x1 x2 ≤
      sumTo (fun x => if x1 ≤ x ∧ x < x2 then ov g m g' m' x else 0) (x2 + w) + 2 * w * min m m' := by
  rw [band_eq_ov g m g' m' w x1 x2 hw]
  have hsplit : ∀ x, (if x1 < x + w ∧ x < x2 + w then ov g m g' m' x else 0) ≤
      (if x1 ≤ x ∧ x < x2 then ov g m g' m' x else 0) +
      ((if x1 - w ≤ x ∧ x < x1 then 1 else 0) + (if x2 ≤ x ∧ x < x2 + w then 1 else 0)) * min m m' := by
    intro x
    have ho := ov_le g m g' m' x
    have hmin : ov g m g' m' x ≤ min m m' := by omega
    by_cases h1 : x1 ≤ x ∧ x < x2
    · rw [ifp h1]
      exact Nat.le_trans (by split <;> omega) (Nat.le_add_right _ _)
    · rw [ifn h1]
      by_cases h0 : x1 < x + w ∧ x < x2 + w
      · rw [ifp h0]
        have hone : 1 ≤ (if x1 - w ≤ x ∧ x < x1 then 1 else 0) + (if x2 ≤ x ∧ x < x2 + w then 1 else 0) := by
          by_cases hlow : x < x1
          · have hl : x1 - w ≤ x ∧ x < x1 := by omega
            rw [ifp hl]; omega
          · have hh : x2 ≤ x ∧ x < x2 + w := by omega
            rw [ifp hh]; omega
        have hmul := Nat.mul_le_mul_right (min m m') hone
        rw [Nat.one_mul] at hmul
        omega
      · rw [ifn h0]; omega
  have h1 := sumTo_mono _ _ (x2 + w) (fun x _ => hsplit x)
  have h2 := sumTo_add (fun x => if x1 ≤ x ∧ x < x2 then ov g m g' m' x else 0)
    (fun x => ((if x1 - w ≤ x ∧ x < x1 then 1 else 0) + (if x2 ≤ x ∧ x < x2 + w then 1 else 0)) * min m m') (x2 + w)
  have h3 : sumTo (fun x => ((if x1 - w ≤ x ∧ x < x1 then 1 else 0) +
      (if x2 ≤ x ∧ x < x2 + w then 1 else 0)) * min m m') (x2 + w) ≤ 2 * w * min m m' := by
    have e : sumTo (fun x => ((if x1 - w ≤ x ∧ x < x1 then 1 else 0) +
        (if x2 ≤ x ∧ x < x2 + w then 1 else 0)) * min m m') (x2 + w) =
        min m m' * sumTo (fun x => (if x1 - w ≤ x ∧ x < x1 then 1 else 0) +
          (if x2 ≤ x ∧ x < x2 + w then 1 else 0)) (x2 + w) := by
      rw [← sumTo_scale]
      exact sumTo_congr _ _ _ (fun x _ => Nat.mul_comm _ _)
    rw [e, ← sumTo_add, count_interval, count_interval, Nat.mul_comm (min m m')]
    apply Nat.mul_le_mul_right
    omega
  omega

#print axioms runs_density
#print axioms slot_ceiling

end E34Gap

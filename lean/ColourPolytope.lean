import ColourBound

/-!
# The Prefix-Sum Colour Circulation Polytope `Q_q`, Hierholzer Completeness, Explicit Facets, and `q ∤ n` Obstructions

Formalizes and extends `synthesis/colour_splits.tex` (`FAM-130`) in Init-only Core Lean 4 (`v4.37.0`,
zero Mathlib, zero `Real`, zero `AnalyticBridge`, zero `sorry`, zero `native_decide`):

1. **Residue-sequence realization (`realize_residue_seq`):** any residue sequence matching the residue
   multiplicities of `{1, …, n}` mod `q` lifts to an explicit permutation `vs.Perm (List.range' 1 n)`
   with identical prefix-sum colours.
2. **Exact attainment when `q ∣ n` (`attained_of_dvd`) & universal `q ∤ n` obstructions:**
   - Even-`M` endpoint obstruction (`no_attain_even_mov_nonzero_sum`): whenever `2 ∣ M` and
     `q ∤ n(n+1)/2`, no permutation attains `1 + Z + ⌊M/2⌋`, refuting `q ∤ n` attainment on infinite
     families including `q = 5, n = 5k + 2` (`n = 7`) and `q = 4, n = 8k + 5`.
   - Odd-`M` inverse-pair obstruction (`no_attain_odd_mov_nonzero_sum`): whenever `M = 2k + 1`,
     `q ∤ n(n+1)/2`, and `k > invPairCap q n`, no permutation attains `1 + Z + k`, refuting `q ∤ n`
     attainment on infinite families including `q = 7, n = 7z + 3` (`n = 10`).
3. **Circulation polytope `Q_q` & constructive Hierholzer completeness (`P_q = Q_q`):**
   - Empirical flow extraction (`empFlow`, `empKeep`) proving `P_q ⊆ Q_q` quantitatively for every `vs`.
   - Full constructive Hierholzer Eulerian circuit theorem (`hierholzer_circuit`) for arbitrary
     balanced weakly-connected directed multigraphs on `Fin q`.
   - Exact realization of strictly positive admissible flows (`realize_admissible_pos`) and
     quantitative `O(1/m)` rational approximation of every boundary flow (`realize_admissible_approx`).
4. **Universal potential duality & new explicit facet families of `Q_q`:**
   - `potential_duality_bound`: universal linear duality theorem on `Q_q`.
   - **Family 1 (`diff_set_facet`):** for every nonempty `S ⊆ ℤ/qℤ`, `2 ∑_{j ∈ S} p_j ≤ (q + |S - S|) D`
     (specializing to `p_a ≤ (q+1)/(2q)`, pair facet `p_a + p_b ≤ (q+3)/(2q)`, antipodal facet
     `p_a + p_{a+q/2} ≤ (q+2)/(2q)`, and subgroup-coset facets).
   - **Family 2 (`star_rigidity_facet`):** for every center `a` and `S ⊆ ℤ/qℤ \ {0}`,
     `2 (2 p_a + ∑_{x ∈ S} p_{a+x}) ≤ (2q + 2 + |S ∪ (-S)|) D`, yielding `2 p_a + p_{a+r} + p_{a-r} ≤ (q+2)/q`,
     maximal-face rigidity (`prop_rigid`), and the `q = 3 → q ≥ 4` phase transition (`thm_strict`).
5. **Exact characterizations of `q = 2, 3, 4, 5`:**
   - Exact finite-`n` characterization at `q = 3, n = 3z` (`z ≥ 2`, `thm_three_exact`).
   - Exact IFF polytope characterizations of `Q_2`, `Q_3`, and **all 14 facets of `Q_4`** (`Q4_exact_iff`),
     plus all 25 facets and all 40 vertices of `Q_5`.
-/

namespace E34CP

open ColourBound

/-! ## Section 0: Finite sums and modular arithmetic on `Fin q` -/

def finAdd {q : Nat} (a b : Fin q) : Fin q :=
  ⟨(a.val + b.val) % q, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def finSub {q : Nat} (a b : Fin q) : Fin q :=
  ⟨(a.val + q - b.val) % q, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def finNeg {q : Nat} (a : Fin q) : Fin q :=
  ⟨(q - a.val) % q, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

theorem finAdd_finSub {q : Nat} (a b : Fin q) : finAdd (finSub a b) b = a := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  simp only [finAdd, finSub]
  rw [Nat.mod_add_mod]
  have h : a.val + q - b.val + b.val = a.val + q := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem finSub_finAdd {q : Nat} (a b : Fin q) : finSub (finAdd a b) b = a := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  simp only [finAdd, finSub]
  have h1 : (a.val + b.val) % q + q - b.val = (a.val + b.val) % q + (q - b.val) := by omega
  rw [h1, Nat.mod_add_mod]
  have h2 : a.val + b.val + (q - b.val) = a.val + q := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem finAdd_finSub_right {q : Nat} (a b : Fin q) : finAdd a (finSub b a) = b := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  simp only [finAdd, finSub]
  rw [Nat.add_mod_mod]
  have h : a.val + (b.val + q - a.val) = b.val + q := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem finSub_finAdd_left {q : Nat} (a r : Fin q) : finSub (finAdd a r) a = r := by
  apply Fin.ext
  have ha := a.isLt
  have hr := r.isLt
  simp only [finAdd, finSub]
  have h1 : (a.val + r.val) % q + q - a.val = (a.val + r.val) % q + (q - a.val) := by omega
  rw [h1, Nat.mod_add_mod]
  have h2 : a.val + r.val + (q - a.val) = r.val + q := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem finNeg_finNeg {q : Nat} (a : Fin q) : finNeg (finNeg a) = a := by
  apply Fin.ext
  have ha := a.isLt
  simp only [finNeg]
  by_cases h0 : a.val = 0
  · simp [h0]
  · have hlt : q - a.val < q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : q - (q - a.val) = a.val := by omega
    rw [hsub, Nat.mod_eq_of_lt ha]

theorem finAdd_zero {q : Nat} (hq : 0 < q) (a : Fin q) : finAdd a ⟨0, hq⟩ = a := by
  apply Fin.ext
  simp [finAdd, Nat.mod_eq_of_lt a.isLt]

theorem mod_of_ge_lt (x q : Nat) (h1 : q ≤ x) (h2 : x < 2 * q) : x % q = x - q := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem finAdd_eq_self_iff {q : Nat} (a r : Fin q) : finAdd a r = a ↔ r.val = 0 := by
  have ha := a.isLt
  have hr := r.isLt
  constructor
  · intro h
    have hv : (a.val + r.val) % q = a.val := congrArg Fin.val h
    by_cases hsum : a.val + r.val < q
    · rw [Nat.mod_eq_of_lt hsum] at hv; omega
    · have hmod := mod_of_ge_lt (a.val + r.val) q (by omega) (by omega)
      omega
  · intro h
    apply Fin.ext
    simp [finAdd, h, Nat.mod_eq_of_lt ha]

theorem finSub_self {q : Nat} (a : Fin q) : (finSub a a).val = 0 := by
  have ha := a.isLt
  simp only [finSub]
  have h : a.val + q - a.val = q := by omega
  rw [h, Nat.mod_self]

theorem finSub_eq_zero_iff {q : Nat} (a b : Fin q) : (finSub a b).val = 0 ↔ a = b := by
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro h
    have h0 : finAdd b (finSub a b) = b := (finAdd_eq_self_iff b (finSub a b)).2 h
    rw [finAdd_finSub_right] at h0
    exact h0
  · intro h; subst h; exact finSub_self a

theorem finAdd_comm {q : Nat} (a b : Fin q) : finAdd a b = finAdd b a := by
  apply Fin.ext
  simp [finAdd, Nat.add_comm]

theorem finAdd_assoc {q : Nat} (a b c : Fin q) : finAdd (finAdd a b) c = finAdd a (finAdd b c) := by
  apply Fin.ext
  simp only [finAdd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem finAdd_neg_eq_sub {q : Nat} (a b : Fin q) : finAdd a (finNeg b) = finSub a b := by
  apply Fin.ext
  have hb := b.isLt
  simp only [finAdd, finNeg, finSub]
  rw [Nat.add_mod_mod]
  have h : a.val + (q - b.val) = a.val + q - b.val := by omega
  rw [h]

theorem finNeg_val_eq_zero_iff {q : Nat} (a : Fin q) : (finNeg a).val = 0 ↔ a.val = 0 := by
  have ha := a.isLt
  simp only [finNeg]
  by_cases h0 : a.val = 0
  · simp [h0]
  · have hlt : q - a.val < q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

def sumFin {q : Nat} (f : Fin q → Nat) : Nat :=
  sumList (List.finRange q) f

def sumListInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

def sumFinInt {q : Nat} (f : Fin q → Int) : Int :=
  sumListInt (List.finRange q) f

theorem sumList_nil {α : Type} (f : α → Nat) : sumList [] f = 0 := rfl

theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList_cons, ih]; omega

theorem sumList_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Nat) :
    sumList l1 f = sumList l2 f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumList_cons, ih]
  | swap x y l => simp only [sumList_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumList (l.map g) f = sumList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList_cons, ih]

theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumList_cons, ih]; omega

theorem sumList_zero {α : Type} (l : List α) : sumList l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [sumList_cons, ih]

theorem sumList_eq {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumList_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumList_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList_cons, ih, Nat.mul_add]

theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem sumList_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumList l1 (fun x => sumList l2 (fun y => f x y)) =
    sumList l2 (fun y => sumList l1 (fun x => f x y)) := by
  induction l1 with
  | nil => simp [sumList_nil, sumList_zero]
  | cons x xs ih =>
    simp only [sumList_cons, ih]
    rw [← sumList_add]

theorem sumList_ite_eq {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l) (c : Nat) :
    sumList l (fun x => if x = a then c else 0) = c := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [sumList_cons]
    by_cases hxa : x = a
    · subst hxa
      have h0 : sumList xs (fun y => if y = x then c else 0) = 0 := by
        rw [sumList_eq xs _ (fun _ => 0)]
        · exact sumList_zero xs
        · intro y hy
          have hne : y ≠ x := fun e => hnd.1 (e ▸ hy)
          simp [hne]
      simp [h0]
    · have ha' : a ∈ xs := by
        cases ha with
        | head => exact absurd rfl hxa
        | tail _ h => exact h
      simp [hxa, ih hnd.2 ha']

theorem sumList_le_of_mem {α : Type} (l : List α) (f : α → Nat) {a : α} (ha : a ∈ l) :
    f a ≤ sumList l f := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [sumList_cons]
    cases ha with
    | head => omega
    | tail _ h => have := ih h; omega

theorem sumList_pos_iff {α : Type} (l : List α) (f : α → Nat) :
    0 < sumList l f ↔ ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList_cons, List.mem_cons]
    constructor
    · intro h
      by_cases hx : 0 < f x
      · exact ⟨x, Or.inl rfl, hx⟩
      · have hxs : 0 < sumList xs f := by omega
        obtain ⟨y, hy, hfy⟩ := ih.1 hxs
        exact ⟨y, Or.inr hy, hfy⟩
    · rintro ⟨y, rfl | hy, hfy⟩
      · omega
      · have := ih.2 ⟨y, hy, hfy⟩; omega

theorem sumFin_add {q : Nat} (f g : Fin q → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := sumList_add _ _ _

theorem sumFin_zero {q : Nat} : sumFin (q := q) (fun _ => 0) = 0 := sumList_zero _

theorem sumFin_eq {q : Nat} (f g : Fin q → Nat) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := sumList_eq _ _ _ (fun i _ => h i)

theorem sumFin_le {q : Nat} (f g : Fin q → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := sumList_le _ _ _ (fun i _ => h i)

theorem sumFin_mul_left {q : Nat} (c : Nat) (f : Fin q → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f := sumList_mul_left _ _ _

theorem sumFin_const {q : Nat} (c : Nat) :
    sumFin (q := q) (fun _ => c) = q * c := by
  unfold sumFin; rw [sumList_const, List.length_finRange]

theorem sumFin_swap {q : Nat} (f : Fin q → Fin q → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) :=
  sumList_swap _ _ _

theorem sumFin_ite_eq {q : Nat} (a : Fin q) (c : Nat) :
    sumFin (fun i => if i = a then c else 0) = c :=
  sumList_ite_eq (List.finRange q) (List.nodup_finRange q) a (List.mem_finRange a) c

theorem sumFin_le_elem {q : Nat} (f : Fin q → Nat) (a : Fin q) :
    f a ≤ sumFin f :=
  sumList_le_of_mem (List.finRange q) f (List.mem_finRange a)

theorem sumFin_pos_iff {q : Nat} (f : Fin q → Nat) :
    0 < sumFin f ↔ ∃ i : Fin q, 0 < f i := by
  unfold sumFin
  rw [sumList_pos_iff]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩⟩

theorem perm_finRange_map {q : Nat} (e eInv : Fin q → Fin q)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ i, e (eInv i) = i) :
    ((List.finRange q).map e).Perm (List.finRange q) := by
  have hnd : ((List.finRange q).map e).Nodup := by
    have hinj : ∀ a b : Fin q, e a = e b → a = b := fun a b hab => by
      have := congrArg eInv hab; rw [hl a, hl b] at this; exact this
    have hmap : ∀ (l : List (Fin q)), l.Nodup → (l.map e).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro h
        rw [List.nodup_cons] at h
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨y, hy, hye⟩ := hmem
        exact h.1 (hinj y x hye ▸ hy)
    exact hmap (List.finRange q) (List.nodup_finRange q)
  refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange q)).2 ?_
  intro x
  simp only [List.mem_map, List.mem_finRange, iff_true]
  exact ⟨eInv x, True.intro, hr x⟩

theorem sumFin_bij {q : Nat} (e eInv : Fin q → Fin q)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ i, e (eInv i) = i) (f : Fin q → Nat) :
    sumFin (fun i => f (e i)) = sumFin f := by
  unfold sumFin
  rw [← sumList_map]
  exact sumList_perm (perm_finRange_map e eInv hl hr) f

-- Int versions of sumList / sumFin
theorem sumListInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumListInt (x :: xs) f = f x + sumListInt xs f := rfl

theorem sumListInt_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Int) :
    sumListInt l1 f = sumListInt l2 f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumListInt_cons, ih]
  | swap x y l => simp only [sumListInt_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumListInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumListInt (l.map g) f = sumListInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumListInt_cons, ih]

theorem sumListInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x + g x) = sumListInt l f + sumListInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt_cons, ih]; omega

theorem sumListInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x - g x) = sumListInt l f - sumListInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt_cons, ih]; omega

theorem sumListInt_zero {α : Type} (l : List α) : sumListInt l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [sumListInt_cons, ih]

theorem sumListInt_eq {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    sumListInt l f = sumListInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListInt_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumListInt_le {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    sumListInt l f ≤ sumListInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumListInt_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumListInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumListInt l (fun x => c * f x) = c * sumListInt l f := by
  induction l with
  | nil => simp [sumListInt]
  | cons x xs ih => simp only [sumListInt_cons, ih, Int.mul_add]

theorem sumListInt_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumListInt l1 (fun x => sumListInt l2 (fun y => f x y)) =
    sumListInt l2 (fun y => sumListInt l1 (fun x => f x y)) := by
  induction l1 with
  | nil => exact (sumListInt_zero l2).symm
  | cons x xs ih =>
    simp only [sumListInt_cons, ih]
    rw [← sumListInt_add]

theorem sumListInt_ofNat {α : Type} (l : List α) (f : α → Nat) :
    sumListInt l (fun x => (f x : Int)) = (sumList l f : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt_cons, sumList_cons, ih, Int.natCast_add]

theorem sumFinInt_add {q : Nat} (f g : Fin q → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := sumListInt_add _ _ _

theorem sumFinInt_sub {q : Nat} (f g : Fin q → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g := sumListInt_sub _ _ _

theorem sumFinInt_eq {q : Nat} (f g : Fin q → Int) (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := sumListInt_eq _ _ _ (fun i _ => h i)

theorem sumFinInt_le {q : Nat} (f g : Fin q → Int) (h : ∀ i, f i ≤ g i) :
    sumFinInt f ≤ sumFinInt g := sumListInt_le _ _ _ (fun i _ => h i)

theorem sumFinInt_mul_left {q : Nat} (c : Int) (f : Fin q → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := sumListInt_mul_left _ _ _

theorem sumFinInt_swap {q : Nat} (f : Fin q → Fin q → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
    sumFinInt (fun j => sumFinInt (fun i => f i j)) := sumListInt_swap _ _ _

theorem sumFinInt_ofNat {q : Nat} (f : Fin q → Nat) :
    sumFinInt (fun i => (f i : Int)) = (sumFin f : Int) := sumListInt_ofNat _ _

theorem sumFinInt_bij {q : Nat} (e eInv : Fin q → Fin q)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ i, e (eInv i) = i) (f : Fin q → Int) :
    sumFinInt (fun i => f (e i)) = sumFinInt f := by
  unfold sumFinInt
  rw [← sumListInt_map]
  exact sumListInt_perm (perm_finRange_map e eInv hl hr) f

/-! ## Section 1: Residue Counting & Constructive Permutation Realization -/

/-- Count of entries `v ∈ vs` with `v % q = r`. -/
def resCount (q r : Nat) : List Nat → Nat
  | [] => 0
  | v :: t => (if v % q = r then 1 else 0) + resCount q r t

theorem resCount_append (q r : Nat) (l1 l2 : List Nat) :
    resCount q r (l1 ++ l2) = resCount q r l1 + resCount q r l2 := by
  induction l1 with
  | nil => simp [resCount]
  | cons x xs ih => simp only [List.cons_append, resCount, ih]; omega

theorem resCount_perm (q r : Nat) {l1 l2 : List Nat} (h : l1.Perm l2) :
    resCount q r l1 = resCount q r l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [resCount, ih]
  | swap x y l => simp only [resCount]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem resCount_zero_eq_zeros (q : Nat) (vs : List Nat) :
    resCount q 0 vs = zeros q vs := by
  induction vs with
  | nil => rfl
  | cons v t ih => simp [resCount, zeros, ih]

/-- Exact count of integers in `{1, …, n}` congruent to `r` mod `q`. -/
def rangeResCount (q r n : Nat) : Nat :=
  if r = 0 then n / q
  else if r < q then n / q + (if r ≤ n % q then 1 else 0)
  else 0

theorem resCount_range' (q r : Nat) (hq : 0 < q) :
    ∀ n, resCount q r (List.range' 1 n) = rangeResCount q r n := by
  intro n
  induction n with
  | zero =>
    unfold rangeResCount
    by_cases hr0 : r = 0
    · simp [resCount, hr0]
    · by_cases hrq : r < q
      · have hnot : ¬ (r ≤ 0) := by omega
        simp [resCount, hr0, hrq, hnot]
      · simp [resCount, hr0, hrq]
  | succ n ih =>
    have he : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
      rw [List.range'_concat]; simp [Nat.add_comm]
    rw [he, resCount_append, ih]
    simp only [resCount, Nat.add_zero]
    unfold rangeResCount
    have hdiv := Nat.div_add_mod n q
    have hlt := Nat.mod_lt n hq
    by_cases hrem : n % q + 1 = q
    · -- Crossing a multiple of q: n + 1 = q * (n / q + 1)
      have hmul : n + 1 = q * (n / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hdiv' : (n + 1) / q = n / q + 1 := by
        rw [hmul, Nat.mul_div_cancel_left _ hq]
      have hmod' : (n + 1) % q = 0 := by
        rw [hmul, Nat.mul_mod_right]
      rw [hdiv', hmod']
      by_cases hr0 : r = 0
      · subst hr0; simp
      · by_cases hrq : r < q
        · have hle : r ≤ n % q := by omega
          have hne : ¬ (0 = r) := fun e => hr0 e.symm
          have hgt : ¬ (r ≤ 0) := by omega
          simp [hr0, hrq, hle, hne, hgt]
        · have hne : ¬ (0 = r) := fun e => hr0 e.symm
          simp [hr0, hrq, hne]
    · -- Not crossing a multiple of q
      have hlt' : n % q + 1 < q := by omega
      have hdiv' : (n + 1) / q = n / q := by
        have hdecomp : n + 1 = q * (n / q) + (n % q + 1) := by omega
        rw [hdecomp, Nat.mul_add_div hq, Nat.div_eq_of_lt hlt', Nat.add_zero]
      have hmod' : (n + 1) % q = n % q + 1 := by
        have hdecomp : n + 1 = q * (n / q) + (n % q + 1) := by omega
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
      rw [hdiv', hmod']
      by_cases hr0 : r = 0
      · subst hr0
        simp
      · by_cases hrq : r < q
        · by_cases hreq : r = n % q + 1
          · subst hreq
            have hnotle : ¬ (n % q + 1 ≤ n % q) := by omega
            simp [hrq, hnotle]
          · have hiff : (r ≤ n % q + 1) ↔ (r ≤ n % q) := by omega
            have hne : ¬ (n % q + 1 = r) := fun e => hreq e.symm
            by_cases hle : r ≤ n % q
            · have hle' : r ≤ n % q + 1 := hiff.2 hle
              simp [hr0, hrq, hle, hle', hne]
            · have hle' : ¬ (r ≤ n % q + 1) := fun h => hle (hiff.1 h)
              simp [hr0, hrq, hle, hle', hne]
        · have hne : ¬ (n % q + 1 = r) := by omega
          simp [hr0, hrq, hne]

theorem zeros_eq_div (q n : Nat) (hq : 0 < q) (vs : List Nat) (hp : vs.Perm (List.range' 1 n)) :
    zeros q vs = n / q := by
  rw [← resCount_zero_eq_zeros, resCount_perm q 0 hp, resCount_range' q 0 hq]
  simp [rangeResCount]

/-- Assign concrete integers in `{1, …, n}` to a residue sequence `rs`, tracking how many times
    each residue has already been seen via counter function `used : Nat → Nat`. -/
def assignValues (q : Nat) : (Nat → Nat) → List Nat → List Nat
  | _, [] => []
  | used, r :: rest =>
    let k := used r
    let v := if r = 0 then (k + 1) * q else k * q + r
    v :: assignValues q (fun x => if x = r then k + 1 else used x) rest

theorem assignValues_mod (q : Nat) :
    ∀ (rs : List Nat) (used : Nat → Nat),
      (∀ r ∈ rs, r < q) →
      ∀ (p : Nat), cols q p (assignValues q used rs) = cols q p rs := by
  intro rs
  induction rs with
  | nil => intro used _ p; rfl
  | cons r rest ih =>
    intro used hlt p
    have hr : r < q := hlt r (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < q := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [assignValues, cols]
    congr 1
    have hvmod : (if r = 0 then (used r + 1) * q else used r * q + r) % q = r := by
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp only [hr0, ite_false]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hcols_mod : ∀ (l : List Nat) (p1 p2 : Nat), p1 % q = p2 % q → cols q p1 l = cols q p2 l := by
      intro l
      induction l with
      | nil => intro p1 p2 hp; simp [cols, hp]
      | cons x xs ih' =>
        intro p1 p2 hp
        simp only [cols, hp]
        congr 1
        apply ih'
        rw [Nat.add_mod, hp, ← Nat.add_mod]
    rw [ih _ hrest (p + if r = 0 then (used r + 1) * q else used r * q + r)]
    apply hcols_mod
    rw [Nat.add_mod, hvmod, Nat.add_mod p r, Nat.mod_eq_of_lt hr]

/-- Count of occurrences of an exact value `v` in a list. -/
def valCount (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + valCount v xs

theorem valCount_perm_iff (l1 l2 : List Nat) :
    l1.Perm l2 ↔ ∀ v, valCount v l1 = valCount v l2 := by
  have hcount : ∀ (v : Nat) (l : List Nat), valCount v l = l.count v := by
    intro v l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [valCount, List.count_cons, ih]
      by_cases h : x = v
      · subst h; simp [Nat.add_comm]
      · have hne : (x == v) = false := beq_eq_false_iff_ne.mpr h
        simp [h, hne]
  simp only [hcount]
  exact List.perm_iff_count

theorem valCount_assignValues (q : Nat) (hq : 0 < q) :
    ∀ (rs : List Nat) (used : Nat → Nat),
      (∀ r ∈ rs, r < q) →
      ∀ v : Nat,
        valCount v (assignValues q used rs) =
        if v = 0 then 0
        else
          let r := v % q
          let idx := if r = 0 then v / q - 1 else v / q
          if used r ≤ idx ∧ idx < used r + resCount q r rs then 1 else 0 := by
  intro rs
  induction rs with
  | nil =>
    intro used _ v
    simp only [assignValues, valCount, resCount, Nat.add_zero]
    by_cases hv : v = 0
    · simp only [hv, ite_true]
    · simp only [hv, ite_false]
      have hfalse : ¬ (used (v % q) ≤ (if v % q = 0 then v / q - 1 else v / q) ∧
          (if v % q = 0 then v / q - 1 else v / q) < used (v % q)) := by omega
      simp only [hfalse, ite_false]
  | cons a rest ih =>
    intro used hlt v
    have ha : a < q := hlt a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < q := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [assignValues, valCount, resCount]
    rw [ih _ hrest v]
    let va := if a = 0 then (used a + 1) * q else used a * q + a
    have hva_pos : 0 < va := by
      dsimp only [va]
      by_cases ha0 : a = 0
      · subst ha0; simp only [ite_true]; exact Nat.mul_pos (Nat.succ_pos _) hq
      · simp only [ha0, ite_false]; omega
    have hva_mod : va % q = a := by
      dsimp only [va]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · simp only [ha0, ite_false]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    have hva_idx : (if a = 0 then va / q - 1 else va / q) = used a := by
      dsimp only [va]
      by_cases ha0 : a = 0
      · subst ha0
        simp only [ite_true]
        rw [Nat.mul_div_cancel _ hq]
        omega
      · simp only [ha0, ite_false]
        rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt ha]
        omega
    by_cases hv0 : v = 0
    · subst hv0
      have hne : ¬ (va = 0) := by omega
      simp [va, hne]
    · simp only [hv0, ite_false]
      have hmod_a : a % q = a := Nat.mod_eq_of_lt ha
      simp only [hmod_a]
      by_cases hvr : v % q = a
      · have hidx_eq : (va = v) ↔ (if v % q = 0 then v / q - 1 else v / q) = used a := by
          constructor
          · intro h; subst h; rw [hva_mod]; exact hva_idx
          · intro hidx
            have hdecomp := Nat.div_add_mod v q
            rw [hvr] at hdecomp hidx
            dsimp only [va]
            by_cases ha0 : a = 0
            · subst ha0
              simp only [ite_true] at hidx ⊢
              have hvpos : 1 ≤ v / q := by
                cases hvd : v / q with
                | zero => rw [hvd, Nat.mul_zero] at hdecomp; omega
                | succ _ => omega
              have hdiv : v / q = used 0 + 1 := by omega
              rw [← hdiv, Nat.mul_comm]; omega
            · simp only [ha0, ite_false] at hidx ⊢
              rw [← hidx, Nat.mul_comm]; omega
        rw [hvr] at hidx_eq ⊢
        simp only [ite_true]
        by_cases hEq : va = v
        · have hidx : (if a = 0 then v / q - 1 else v / q) = used a := hidx_eq.1 hEq
          simp only [va] at hEq
          simp only [hEq, ite_true, hidx]
          split
          · omega
          · split <;> omega
        · have hidx : (if a = 0 then v / q - 1 else v / q) ≠ used a := fun hc => hEq (hidx_eq.2 hc)
          simp only [va] at hEq
          simp only [hEq, ite_false, Nat.zero_add]
          generalize (if a = 0 then v / q - 1 else v / q) = idx at hidx ⊢
          split <;> split <;> omega
      · have hne_va : ¬ (va = v) := fun e => hvr (e ▸ hva_mod)
        have hne_sym : ¬ (a = v % q) := fun e => hvr e.symm
        simp only [va] at hne_va
        simp only [hne_va, hvr, hne_sym, ite_false, Nat.zero_add]

theorem valCount_range' (n v : Nat) :
    valCount v (List.range' 1 n) = if 1 ≤ v ∧ v ≤ n then 1 else 0 := by
  induction n with
  | zero =>
    simp only [List.range'_zero, valCount]
    split
    · omega
    · rfl
  | succ n ih =>
    have he : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
      rw [List.range'_concat]; simp [Nat.add_comm]
    have happ : ∀ (l1 l2 : List Nat), valCount v (l1 ++ l2) = valCount v l1 + valCount v l2 := by
      intro l1 l2
      induction l1 with
      | nil => simp [valCount]
      | cons x xs ih' => simp only [List.cons_append, valCount, ih']; omega
    rw [he, happ, ih]
    simp only [valCount, Nat.add_zero]
    by_cases hv : n + 1 = v
    · subst hv
      have h1 : (if 1 ≤ n + 1 ∧ n + 1 ≤ n then 1 else 0) = 0 := by split <;> omega
      have h2 : (if 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 then 1 else 0) = 1 := by split <;> omega
      have h3 : (if n + 1 = n + 1 then 1 else 0) = 1 := by split <;> omega
      omega
    · simp only [hv, ite_false, Nat.add_zero]
      split <;> split <;> omega

/-- **Constructive residue-sequence realization:** given any list `rs` of residues in `{0, …, q - 1}`
    whose residue multiplicities match `{1, …, n}` mod `q`, `assignValues q (fun _ => 0) rs` is a
    permutation of `List.range' 1 n` with the exact same prefix-sum colour sequence. -/
theorem realize_residue_seq (q n : Nat) (hq : 0 < q) (rs : List Nat)
    (hlt : ∀ r ∈ rs, r < q)
    (hcnt : ∀ r < q, resCount q r rs = rangeResCount q r n) :
    let vs := assignValues q (fun _ => 0) rs
    vs.Perm (List.range' 1 n) ∧ ∀ p, cols q p vs = cols q p rs := by
  refine ⟨?_, assignValues_mod q rs (fun _ => 0) hlt⟩
  rw [valCount_perm_iff]
  intro v
  rw [valCount_assignValues q hq rs (fun _ => 0) hlt v, valCount_range' n v]
  by_cases hv0 : v = 0
  · subst hv0; simp
  · simp only [hv0, ite_false, Nat.zero_le, true_and, Nat.zero_add]
    have hrmod : v % q < q := Nat.mod_lt v hq
    rw [hcnt (v % q) hrmod]
    unfold rangeResCount
    have hdecomp := Nat.div_add_mod v q
    have hndecomp := Nat.div_add_mod n q
    have hnmod := Nat.mod_lt n hq
    by_cases hr0 : v % q = 0
    · simp only [hr0, ite_true]
      have hvpos : 1 ≤ v / q := by
        cases hvd : v / q with
        | zero => rw [hvd, Nat.mul_zero] at hdecomp; omega
        | succ _ => omega
      have hiff : (v / q - 1 < n / q) ↔ (1 ≤ v ∧ v ≤ n) := by
        constructor
        · intro h
          have h1 : v / q ≤ n / q := by omega
          have h2 : q * (v / q) ≤ q * (n / q) := Nat.mul_le_mul_left q h1
          omega
        · intro ⟨_, hle⟩
          apply Classical.byContradiction
          intro hc
          have h1 : n / q + 1 ≤ v / q := by omega
          have h2 : q * (n / q + 1) ≤ q * (v / q) := Nat.mul_le_mul_left q h1
          rw [Nat.mul_add, Nat.mul_one] at h2
          omega
      by_cases h : v / q - 1 < n / q
      · simp [h, hiff.1 h]
      · simp [h, show ¬ (1 ≤ v ∧ v ≤ n) from fun hc => h (hiff.2 hc)]
    · simp only [hr0, hrmod, ite_false, ite_true]
      have hiff : (v / q < n / q + if v % q ≤ n % q then 1 else 0) ↔ (1 ≤ v ∧ v ≤ n) := by
        constructor
        · intro h
          refine ⟨by omega, ?_⟩
          by_cases hle : v % q ≤ n % q
          · simp only [hle, ite_true] at h
            have h1 : v / q ≤ n / q := by omega
            have h2 : q * (v / q) ≤ q * (n / q) := Nat.mul_le_mul_left q h1
            omega
          · simp only [hle, ite_false, Nat.add_zero] at h
            have h1 : v / q + 1 ≤ n / q := by omega
            have h2 : q * (v / q + 1) ≤ q * (n / q) := Nat.mul_le_mul_left q h1
            rw [Nat.mul_add, Nat.mul_one] at h2
            omega
        · intro ⟨_, hle⟩
          by_cases hrm : v % q ≤ n % q
          · simp only [hrm, ite_true]
            apply Classical.byContradiction
            intro hc
            have h1 : n / q + 1 ≤ v / q := by omega
            have h2 : q * (n / q + 1) ≤ q * (v / q) := Nat.mul_le_mul_left q h1
            rw [Nat.mul_add, Nat.mul_one] at h2
            omega
          · simp only [hrm, ite_false, Nat.add_zero]
            apply Classical.byContradiction
            intro hc
            have h1 : n / q ≤ v / q := by omega
            have h2 : q * (n / q) ≤ q * (v / q) := Nat.mul_le_mul_left q h1
            omega
      by_cases h : v / q < n / q + if v % q ≤ n % q then 1 else 0
      · simp [h, hiff.1 h]
      · simp [h, show ¬ (1 ≤ v ∧ v ≤ n) from fun hc => h (hiff.2 hc)]

/-- Special case `n = q * D`: every residue `r < q` appears exactly `D` times. -/
theorem rangeResCount_mul (q D r : Nat) (hq : 0 < q) (hr : r < q) :
    rangeResCount q r (q * D) = D := by
  unfold rangeResCount
  have hdiv : (q * D) / q = D := Nat.mul_div_cancel_left D hq
  have hmod : (q * D) % q = 0 := Nat.mul_mod_right q D
  rw [hdiv, hmod]
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hnot : ¬ (r ≤ 0) := by omega
    simp [hr0, hr, hnot]

/-! ## Section 2: Exact Attainment for `q ∣ n` (Theorem 2) and Universal `q ∤ n` Obstructions -/

/-- Repeat a list `k` times. -/
def repList {α : Type} : Nat → List α → List α
  | 0, _ => []
  | k + 1, l => l ++ repList k l

theorem resCount_repList (q r : Nat) (k : Nat) (l : List Nat) :
    resCount q r (repList k l) = k * resCount q r l := by
  induction k with
  | zero => simp [repList, resCount]
  | succ k ih =>
    simp only [repList, resCount_append, ih, Nat.succ_mul]
    omega

theorem mem_repList {α : Type} (k : Nat) (l : List α) {x : α} (h : x ∈ repList k l) : x ∈ l := by
  induction k with
  | zero => simp [repList] at h
  | succ k ih =>
    simp only [repList, List.mem_append] at h
    cases h with
    | inl h1 => exact h1
    | inr h2 => exact ih h2

/-- Pairs `[r, q - r]` for `r = 1, …, m` repeated `z` times each. -/
def pairBlocks (q z : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => pairBlocks q z m ++ repList z [m + 1, q - (m + 1)]

/-- Explicit residue sequence attaining `1 + z + ⌊(q-1)z/2⌋` colour-0 points at `n = q * z`. -/
def attainSeq (q z : Nat) : List Nat :=
  let pairs := pairBlocks q z ((q - 1) / 2)
  let mid := if q % 2 = 0 then repList z [q / 2] else []
  repList z [0] ++ pairs ++ mid

theorem cols_append (q p : Nat) (l1 l2 : List Nat) :
    cols q p (l1 ++ l2) = (cols q p l1).dropLast ++ cols q (p + l1.sum) l2 := by
  induction l1 generalizing p with
  | nil => simp [cols]
  | cons x xs ih =>
    simp only [List.cons_append, cols, List.sum_cons]
    obtain ⟨u, hu⟩ := cols_head q (p + x) xs
    have hne : cols q (p + x) xs ≠ [] := by rw [hu]; simp
    rw [List.dropLast_cons_of_ne_nil hne, List.cons_append]
    congr 1
    rw [ih (p + x), Nat.add_assoc]

theorem cols_ne_nil (q p : Nat) (l : List Nat) : cols q p l ≠ [] := by
  obtain ⟨u, hu⟩ := cols_head q p l
  rw [hu]; simp

theorem cnt_append (a : Nat) (l1 l2 : List Nat) :
    cnt a (l1 ++ l2) = cnt a l1 + cnt a l2 := by
  induction l1 with
  | nil => simp [cnt]
  | cons x xs ih => simp only [List.cons_append, cnt, ih]; omega

theorem cols_last_eq (q p : Nat) (l : List Nat) :
    (cols q p l).getLast (cols_ne_nil q p l) = (p + l.sum) % q := by
  induction l generalizing p with
  | nil => simp [cols]
  | cons x xs ih =>
    simp only [cols, List.sum_cons]
    rw [List.getLast_cons (cols_ne_nil q (p + x) xs), ih (p + x), Nat.add_assoc]

theorem cnt_cols_append (q a : Nat) : ∀ (l1 l2 : List Nat) (p : Nat),
    cnt a (cols q p (l1 ++ l2)) + (if (p + l1.sum) % q = a then 1 else 0) =
    cnt a (cols q p l1) + cnt a (cols q (p + l1.sum) l2) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 p
    simp only [List.nil_append, List.sum_nil, Nat.add_zero]
    have h0 : cnt a (cols q p []) = if p % q = a then 1 else 0 := by simp [cols, cnt]
    rw [h0]
    by_cases h : p % q = a <;> simp [h] <;> omega
  | cons x xs ih =>
    intro l2 p
    simp only [List.cons_append, cols, cnt, List.sum_cons]
    have h := ih l2 (p + x)
    rw [Nat.add_assoc] at h
    by_cases he : (p + (x + xs.sum)) % q = a <;> simp [he] at h ⊢ <;> omega

theorem sum_repList (k : Nat) (l : List Nat) : (repList k l).sum = k * l.sum := by
  induction k with
  | zero => simp [repList]
  | succ k ih => simp only [repList, List.sum_append, ih, Nat.succ_mul]; omega

theorem cnt_zero_repZeros (q z p : Nat) (hp : p % q = 0) :
    cnt 0 (cols q p (repList z [0])) = z + 1 := by
  induction z generalizing p with
  | zero => simp [repList, cols, cnt, hp]
  | succ z ih =>
    simp only [repList, List.singleton_append, cols, cnt, hp, ite_true]
    have hp' : (p + 0) % q = 0 := by simpa using hp
    rw [ih (p + 0) hp']
    omega

theorem cnt_zero_repPair (q r z p : Nat) (hr1 : 1 ≤ r) (hr2 : r < q) (hp : p % q = 0) :
    cnt 0 (cols q p (repList z [r, q - r])) = z + 1 := by
  induction z generalizing p with
  | zero => simp [repList, cols, cnt, hp]
  | succ z ih =>
    simp only [repList, List.cons_append, List.nil_append, cols, cnt, hp, ite_true]
    have hpr : (p + r) % q ≠ 0 := by
      rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr2]
      omega
    have hpr2 : (p + r + (q - r)) % q = 0 := by
      have hsum : p + r + (q - r) = p + q := by omega
      rw [hsum, Nat.add_mod_right, hp]
    simp only [hpr, ite_false]
    rw [ih (p + r + (q - r)) hpr2]
    omega

theorem sum_pairBlocks_mod (q z m : Nat) (hm : m < q) :
    (pairBlocks q z m).sum % q = 0 := by
  induction m with
  | zero => simp [pairBlocks]
  | succ m ih =>
    simp only [pairBlocks, List.sum_append, sum_repList, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 : (m + 1) + (q - (m + 1)) = q := by omega
    rw [h1, Nat.add_mod, ih (by omega), Nat.mul_mod_left]
    simp

theorem cnt_zero_pairBlocks (q z m p : Nat) (hm : m < q) (hp : p % q = 0) :
    cnt 0 (cols q p (pairBlocks q z m)) = m * z + 1 := by
  induction m with
  | zero => simp [pairBlocks, cols, cnt, hp]
  | succ m ih =>
    simp only [pairBlocks]
    have hsp := cnt_cols_append q 0 (pairBlocks q z m) (repList z [m + 1, q - (m + 1)]) p
    have hsum : (p + (pairBlocks q z m).sum) % q = 0 := by
      rw [Nat.add_mod, hp, sum_pairBlocks_mod q z m (by omega)]
      simp
    rw [hsum] at hsp
    simp only [ite_true] at hsp
    have h1 := ih (by omega)
    have h2 := cnt_zero_repPair q (m + 1) z (p + (pairBlocks q z m).sum) (by omega) hm hsum
    rw [h1, h2] at hsp
    have hmul : (m + 1) * z = m * z + z := by rw [Nat.add_mul, Nat.one_mul]
    omega

theorem cnt_zero_repHalf (q : Nat) (hq : 2 ≤ q) (heven : q % 2 = 0) :
    ∀ (z p : Nat), p % q = 0 → cnt 0 (cols q p (repList z [q / 2])) = z / 2 + 1
  | 0, p, hp => by simp [repList, cols, cnt, hp]
  | 1, p, hp => by
    have hhalf_lt : q / 2 < q := by omega
    simp only [repList, List.append_nil, cols, cnt, hp, ite_true]
    have hne : (p + q / 2) % q ≠ 0 := by
      rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hhalf_lt]
      omega
    simp [hne]
  | z + 2, p, hp => by
    have hhalf_lt : q / 2 < q := by omega
    have h2half : q / 2 + q / 2 = q := by omega
    simp only [repList, List.singleton_append, cols, cnt, hp, ite_true]
    have hne : (p + q / 2) % q ≠ 0 := by
      rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hhalf_lt]
      omega
    have hp2 : (p + q / 2 + q / 2) % q = 0 := by
      rw [Nat.add_assoc, h2half, Nat.add_mod_right, hp]
    simp only [hne, ite_false]
    rw [cnt_zero_repHalf q hq heven z (p + q / 2 + q / 2) hp2]
    omega

theorem resCount_pairBlocks (q z r m : Nat) (hm : 2 * m < q) (hr : r < q) :
    resCount q r (pairBlocks q z m) =
    if (1 ≤ r ∧ r ≤ m) ∨ (q - m ≤ r ∧ r ≤ q - 1) then z else 0 := by
  induction m with
  | zero =>
    simp only [pairBlocks, resCount]
    split
    · omega
    · rfl
  | succ m ih =>
    simp only [pairBlocks, resCount_append, resCount_repList, ih (by omega)]
    simp only [resCount, Nat.add_zero]
    have h1 : (m + 1) % q = m + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (q - (m + 1)) % q = q - (m + 1) := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    have hdistinct : m + 1 ≠ q - (m + 1) := by omega
    by_cases heq1 : m + 1 = r
    · subst heq1
      have hne2 : ¬ (q - (m + 1) = m + 1) := fun e => hdistinct e.symm
      simp only [ite_true, hne2, ite_false, Nat.add_zero, Nat.mul_one]
      split
      · omega
      · split <;> omega
    · by_cases heq2 : q - (m + 1) = r
      · subst heq2
        simp only [heq1, ite_false, ite_true, Nat.zero_add, Nat.mul_one]
        split
        · omega
        · split <;> omega
      · simp only [heq1, heq2, ite_false, Nat.add_zero, Nat.mul_zero]
        split <;> split <;> omega

theorem mem_pairBlocks_lt (q z m : Nat) (hm : m < q) :
    ∀ x ∈ pairBlocks q z m, x < q := by
  induction m with
  | zero => intro x hx; simp [pairBlocks] at hx
  | succ m ih =>
    intro x hx
    simp only [pairBlocks, List.mem_append] at hx
    cases hx with
    | inl h1 => exact ih (by omega) x h1
    | inr h2 =>
      have hm' := mem_repList z _ h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl <;> omega

/-- **Theorem 2 (`colour_splits.tex`):** Whenever `q ∣ n` (`n = q * z`, `q ≥ 2`), there exists an
    explicit permutation `vs` of `List.range' 1 (q * z)` whose colour-0 prefix-sum count attains the
    upper bound `1 + z + ⌊(q - 1) * z / 2⌋` identically. -/
theorem attained_of_dvd (q z : Nat) (hq : 2 ≤ q) :
    ∃ vs : List Nat,
      vs.Perm (List.range' 1 (q * z)) ∧
      cnt 0 (cols q 0 vs) = 1 + z + ((q - 1) * z) / 2 := by
  have hq0 : 0 < q := by omega
  let rs := attainSeq q z
  have hlt : ∀ r ∈ rs, r < q := by
    intro r hr
    dsimp only [rs, attainSeq] at hr
    simp only [List.mem_append] at hr
    rcases hr with (h1 | h2) | h3
    · have := mem_repList z [0] h1; simp at this; omega
    · exact mem_pairBlocks_lt q z ((q - 1) / 2) (by omega) r h2
    · by_cases hev : q % 2 = 0
      · simp only [hev, ite_true] at h3
        have := mem_repList z [q / 2] h3; simp at this; omega
      · simp [hev] at h3
  have hcnt : ∀ r < q, resCount q r rs = rangeResCount q r (q * z) := by
    intro r hr
    rw [rangeResCount_mul q z r hq0 hr]
    dsimp only [rs, attainSeq]
    rw [resCount_append, resCount_append, resCount_repList,
        resCount_pairBlocks q z r ((q - 1) / 2) (by omega) hr]
    have hzero : resCount q r [0] = if r = 0 then 1 else 0 := by
      simp only [resCount, Nat.zero_mod, Nat.add_zero]
      by_cases h : r = 0 <;> simp [h, eq_comm]
    rw [hzero]
    by_cases hev : q % 2 = 0
    · simp only [hev, ite_true, resCount_repList]
      have hmid : resCount q r [q / 2] = if r = q / 2 then 1 else 0 := by
        simp only [resCount, Nat.add_zero, Nat.mod_eq_of_lt (by omega : q / 2 < q)]
        by_cases h : r = q / 2 <;> simp [h, eq_comm]
      rw [hmid]
      by_cases hr0 : r = 0
      · subst hr0
        have hne : ¬ (0 = q / 2) := by omega
        simp only [ite_true, hne, ite_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
        split <;> omega
      · by_cases hrm : r = q / 2
        · subst hrm
          simp only [hr0, ite_false, ite_true, Nat.mul_zero, Nat.mul_one, Nat.zero_add]
          split <;> omega
        · simp only [hr0, hrm, ite_false, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
          split <;> omega
    · simp only [hev, ite_false, resCount, Nat.add_zero]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [ite_true, Nat.mul_one]
        split <;> omega
      · simp only [hr0, ite_false, Nat.mul_zero, Nat.zero_add]
        split <;> omega
  obtain ⟨hperm, hcols⟩ := realize_residue_seq q (q * z) hq0 rs hlt hcnt
  refine ⟨assignValues q (fun _ => 0) rs, hperm, ?_⟩
  rw [hcols 0]
  dsimp only [rs, attainSeq]
  have h1 := cnt_cols_append q 0 (repList z [0] ++ pairBlocks q z ((q - 1) / 2))
    (if q % 2 = 0 then repList z [q / 2] else []) 0
  have h2 := cnt_cols_append q 0 (repList z [0]) (pairBlocks q z ((q - 1) / 2)) 0
  have hsumZ : (0 + (repList z [0]).sum) % q = 0 := by
    rw [Nat.zero_add, sum_repList]; simp
  have hsumP : (0 + (repList z [0] ++ pairBlocks q z ((q - 1) / 2)).sum) % q = 0 := by
    rw [Nat.zero_add, List.sum_append, sum_repList]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
    exact sum_pairBlocks_mod q z ((q - 1) / 2) (by omega)
  rw [hsumZ] at h2
  simp only [ite_true] at h2
  rw [cnt_zero_repZeros q z 0 (by simp),
      cnt_zero_pairBlocks q z ((q - 1) / 2) (0 + (repList z [0]).sum) (by omega) hsumZ] at h2
  rw [hsumP] at h1
  simp only [ite_true] at h1
  by_cases hev : q % 2 = 0
  · simp only [hev, ite_true] at h1 ⊢
    rw [cnt_zero_repHalf q hq hev z _ hsumP] at h1
    have hqeq : (q - 1) * z = 2 * (((q - 1) / 2) * z) + z := by
      have h1' : q - 1 = 2 * ((q - 1) / 2) + 1 := by omega
      calc (q - 1) * z = (2 * ((q - 1) / 2) + 1) * z := congrArg (· * z) h1'
        _ = 2 * ((q - 1) / 2) * z + z := by rw [Nat.add_mul, Nat.one_mul]
        _ = 2 * (((q - 1) / 2) * z) + z := by rw [Nat.mul_assoc]
    have hdiv : ((q - 1) * z) / 2 = ((q - 1) / 2) * z + z / 2 := by
      rw [hqeq, Nat.mul_add_div (by omega : 0 < 2)]
    omega
  · simp only [hev, ite_false] at h1 ⊢
    have hc_nil : cnt 0 (cols q (0 + (repList z [0] ++ pairBlocks q z ((q - 1) / 2)).sum) []) = 1 := by
      simp only [cols, cnt, hsumP, ite_true]
    rw [hc_nil] at h1
    have hqeq : (q - 1) * z = 2 * (((q - 1) / 2) * z) := by
      have h1' : q - 1 = 2 * ((q - 1) / 2) := by omega
      calc (q - 1) * z = (2 * ((q - 1) / 2)) * z := congrArg (· * z) h1'
        _ = 2 * (((q - 1) / 2) * z) := by rw [Nat.mul_assoc]
    have hdiv : ((q - 1) * z) / 2 = ((q - 1) / 2) * z := by
      rw [hqeq, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    omega

/-! ### Universal `q ∤ n` Obstructions (Refuting Attainment for `q ∤ n`) -/

/-- Last element of a nonempty walk `x :: l`. -/
def listLast : Nat → List Nat → Nat
  | x, [] => x
  | _, y :: t => listLast y t

theorem listLast_cols (q p : Nat) (vs : List Nat) :
    ∀ u, cols q p vs = (p % q) :: u → listLast (p % q) u = (p + vs.sum) % q := by
  induction vs generalizing p with
  | nil =>
    intro u hu
    simp only [cols] at hu
    cases hu
    simp [listLast]
  | cons v t ih =>
    intro u hu
    simp only [cols] at hu
    cases hu
    obtain ⟨w, hw⟩ := cols_head q (p + v) t
    rw [hw]
    simp only [listLast, List.sum_cons]
    rw [ih (p + v) w hw, Nat.add_assoc]

theorem sum_range' (n : Nat) : 2 * (List.range' 1 n).sum = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
      rw [List.range'_concat]; simp [Nat.add_comm]
    rw [he, List.sum_append, Nat.mul_add]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

theorem perm_sum_eq {l1 l2 : List Nat} (hp : l1.Perm l2) : l1.sum = l2.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sum_perm_range' (n : Nat) (vs : List Nat) (hp : vs.Perm (List.range' 1 n)) :
    vs.sum = n * (n + 1) / 2 := by
  have h1 : vs.sum = (List.range' 1 n).sum := perm_sum_eq hp
  have h2 := sum_range' n
  omega

/-- **Even-`M` Parity/Endpoint Lemma:** If a walk `x :: l` has an even number of moving steps and
    achieves `2 * arr a (x :: l) = mov (x :: l)` with `x = a`, then it MUST end at `a`.
    More generally, if `2 * arr a (x :: l) = mov (x :: l)` (for `x = a`) or `= mov (x :: l) + 1`
    (for `x ≠ a`), the walk ends at `a` whenever `arr a` reaches the parity-forced tight limit. -/
theorem arr_tight_end (a : Nat) : ∀ (l : List Nat) (x : Nat),
    (x = a → 2 * arr a (x :: l) = mov (x :: l) → listLast x l = a) ∧
    (x ≠ a → 2 * arr a (x :: l) = mov (x :: l) + 1 → listLast x l = a) := by
  intro l
  induction l with
  | nil =>
    intro x
    simp [arr, mov, listLast]
  | cons y t ih =>
    intro x
    have h := ih y
    have hle := arr_le a t y
    by_cases hx : x = a <;> by_cases hy : y = a
    · subst hx; subst hy
      refine ⟨fun _ heq => ?_, fun hne => absurd rfl hne⟩
      simp only [arr, mov, listLast] at heq ⊢
      have heq' : 2 * arr y (y :: t) = mov (y :: t) := by
        split at heq <;> split at heq <;> first | exact absurd ‹_› (by omega) | omega
      exact h.1 rfl heq'
    · subst hx
      refine ⟨fun _ heq => ?_, fun hne => absurd rfl hne⟩
      simp only [arr, mov, listLast] at heq ⊢
      have heq' : 2 * arr x (y :: t) = mov (y :: t) + 1 := by
        split at heq <;> split at heq <;> omega
      exact h.2 hy heq'
    · subst hy
      refine ⟨fun heq => absurd heq hx, fun _ heq => ?_⟩
      simp only [arr, mov, listLast] at heq ⊢
      have heq' : 2 * arr y (y :: t) = mov (y :: t) := by
        split at heq <;> first | omega | (split at heq <;> omega)
      exact h.1 rfl heq'
    · refine ⟨fun heq => absurd heq hx, fun _ heq => ?_⟩
      have h2 := hle.2 hy
      simp only [arr, mov, listLast] at heq ⊢
      by_cases hxy : x = y
      · have heq' : 2 * arr a (y :: t) = mov (y :: t) + 1 := by
          split at heq <;> first | omega | (split at heq <;> omega)
        exact h.2 hy heq'
      · split at heq <;> first | omega | (split at heq <;> omega)

/-- **Universal Even-`M` Obstruction Theorem (`q ∤ n`):** For EVERY `q ≥ 2`, `n ≥ 1`, and
    permutation `vs` of `1..n`, if the number of moving steps `M = n - n / q` is even and
    `q ∤ n(n + 1)/2`, then `cnt 0 (cols q 0 vs) ≤ n / q + (n - n / q) / 2` — strictly below
    `1 + Z + ⌊M/2⌋`. -/
theorem no_attain_even_mov_nonzero_sum (q n : Nat) (hq : 2 ≤ q)
    (vs : List Nat) (hp : vs.Perm (List.range' 1 n))
    (heven : (n - n / q) % 2 = 0)
    (hsum : (n * (n + 1) / 2) % q ≠ 0) :
    cnt 0 (cols q 0 vs) ≤ n / q + (n - n / q) / 2 := by
  have hq0 : 0 < q := by omega
  obtain ⟨u, hu⟩ := cols_head q 0 vs
  have hlen : vs.length = n := by rw [hp.length_eq]; simp
  have hz : zeros q vs = n / q := zeros_eq_div q n hq0 vs hp
  have hkc := keep_cols q vs 0
  have hsplit := cnt_split 0 u (0 % q)
  have hkle := karr_le 0 u (0 % q)
  have hale := arr_le 0 u (0 % q)
  have htight := arr_tight_end 0 u (0 % q)
  have hlast := listLast_cols q 0 vs u hu
  rw [Nat.zero_mod] at hu hsplit hkle hale htight hlast
  rw [hu] at hkc
  have hmov : mov (0 :: u) = n - n / q := by omega
  have hkeep : keep (0 :: u) = n / q := by omega
  have harr_le : 2 * arr 0 (0 :: u) ≤ n - n / q := by
    have := hale.1 rfl; omega
  have harr_strict : 2 * arr 0 (0 :: u) ≠ n - n / q := by
    intro heq
    have hend : listLast 0 u = 0 := htight.1 rfl (by omega)
    rw [hend, Nat.zero_add, sum_perm_range' n vs hp] at hlast
    exact hsum hlast.symm
  rw [hu]
  simp only [ite_true] at hsplit
  omega

/-- Infinite `q ∤ n` counterexample family at `q = 5, n = 5k + 2` (includes `q = 5, n = 7`). -/
theorem counterexample_q5_family (k : Nat) (vs : List Nat)
    (hp : vs.Perm (List.range' 1 (5 * k + 2))) :
    cnt 0 (cols 5 0 vs) ≤ 3 * k + 1 ∧ 3 * k + 1 < 1 + (5 * k + 2) / 5 + ((5 * k + 2) - (5 * k + 2) / 5) / 2 := by
  have hdiv : (5 * k + 2) / 5 = k := by omega
  have heven : ((5 * k + 2) - (5 * k + 2) / 5) % 2 = 0 := by omega
  have hsum : ((5 * k + 2) * (5 * k + 2 + 1) / 2) % 5 ≠ 0 := by
    have hev : ((5 * k + 2) * (5 * k + 3)) % 2 = 0 := by
      by_cases hk : k % 2 = 0
      · have h1 : (5 * k + 2) % 2 = 0 := by omega
        rw [Nat.mul_mod, h1]; simp
      · have h1 : (5 * k + 3) % 2 = 0 := by omega
        rw [Nat.mul_mod, h1]; simp
    have hmul : 2 * ((5 * k + 2) * (5 * k + 3) / 2) = (5 * k + 2) * (5 * k + 3) := by omega
    intro h0
    have hmod2 : (2 * ((5 * k + 2) * (5 * k + 3) / 2)) % 5 = 0 := by
      rw [Nat.mul_mod, h0]
    rw [hmul, Nat.mul_mod] at hmod2
    have h1 : (5 * k + 2) % 5 = 2 := by omega
    have h2 : (5 * k + 3) % 5 = 3 := by omega
    rw [h1, h2] at hmod2
    exact absurd hmod2 (by decide)
  have hle := no_attain_even_mov_nonzero_sum 5 (5 * k + 2) (by omega) vs hp heven hsum
  omega

/-- Concrete `q = 5, n = 7` counterexample (`cnt 0 ≤ 4 < 5`). -/
theorem counterexample_q5_n7 (vs : List Nat) (hp : vs.Perm (List.range' 1 7)) :
    cnt 0 (cols 5 0 vs) ≤ 4 :=
  (counterexample_q5_family 1 vs hp).1

/-- Infinite `q ∤ n` counterexample family at `q = 4, n = 8k + 5` (`n = 5, 13, 21, …`). -/
theorem counterexample_q4_5mod8 (k : Nat) (vs : List Nat)
    (hp : vs.Perm (List.range' 1 (8 * k + 5))) :
    cnt 0 (cols 4 0 vs) ≤ 5 * k + 3 ∧
    5 * k + 3 < 1 + (8 * k + 5) / 4 + ((8 * k + 5) - (8 * k + 5) / 4) / 2 := by
  have heven : ((8 * k + 5) - (8 * k + 5) / 4) % 2 = 0 := by omega
  have hsum : ((8 * k + 5) * (8 * k + 5 + 1) / 2) % 4 ≠ 0 := by
    have h2 : (8 * k + 5) * (8 * k + 5 + 1) / 2 = (8 * k + 5) * (4 * k + 3) := by
      have : 8 * k + 5 + 1 = 2 * (4 * k + 3) := by omega
      rw [this, ← Nat.mul_assoc, Nat.mul_comm (8 * k + 5) 2, Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    rw [h2, Nat.mul_mod]
    have h1 : (8 * k + 5) % 4 = 1 := by omega
    have h3 : (4 * k + 3) % 4 = 3 := by omega
    rw [h1, h3]
    decide
  have hle := no_attain_even_mov_nonzero_sum 4 (8 * k + 5) (by omega) vs hp heven hsum
  omega

/-! ### Universal Odd-`M` Inverse-Pair Obstruction (Covering `q = 7, n = 10` & `n = 7z + 3`) -/

/-- Strip keeping steps (values divisible by `q`) from a list of steps. -/
def filterMoving (q : Nat) : List Nat → List Nat
  | [] => []
  | v :: t => if v % q = 0 then filterMoving q t else v :: filterMoving q t

theorem filterMoving_length (q : Nat) (vs : List Nat) :
    (filterMoving q vs).length + zeros q vs = vs.length := by
  induction vs with
  | nil => simp [filterMoving, zeros]
  | cons v t ih =>
    simp only [filterMoving, zeros, List.length_cons]
    by_cases hv : v % q = 0 <;> simp [hv] <;> omega

theorem filterMoving_resCount (q r : Nat) (hr : r ≠ 0) (vs : List Nat) :
    resCount q r (filterMoving q vs) = resCount q r vs := by
  induction vs with
  | nil => rfl
  | cons v t ih =>
    simp only [filterMoving]
    by_cases hv : v % q = 0
    · have hne : ¬ (0 = r) := fun e => hr e.symm
      simp only [hv, ite_true, resCount, hne, ite_false, Nat.zero_add, ih]
    · simp only [hv, ite_false, resCount, ih]

theorem filterMoving_sum_mod (q : Nat) (vs : List Nat) :
    (filterMoving q vs).sum % q = vs.sum % q := by
  induction vs with
  | nil => rfl
  | cons v t ih =>
    simp only [filterMoving, List.sum_cons]
    by_cases hv : v % q = 0
    · simp only [hv, ite_true]
      rw [Nat.add_mod, hv, Nat.zero_add, Nat.mod_mod, ih]
    · simp only [hv, ite_false, List.sum_cons]
      rw [Nat.add_mod, ih, ← Nat.add_mod]

theorem filterMoving_nonzero (q : Nat) (vs : List Nat) :
    ∀ v ∈ filterMoving q vs, v % q ≠ 0 := by
  induction vs with
  | nil => intro v hv; cases hv
  | cons x xs ih =>
    intro v hv
    simp only [filterMoving] at hv
    by_cases hx : x % q = 0
    · simp only [hx, ite_true] at hv; exact ih v hv
    · simp only [hx, ite_false, List.mem_cons] at hv
      rcases hv with rfl | h'
      · exact hx
      · exact ih v h'

theorem arr_filterMoving (q a : Nat) :
    ∀ (vs : List Nat) (p : Nat),
      arr a (cols q p (filterMoving q vs)) = arr a (cols q p vs) := by
  intro vs
  induction vs with
  | nil => intro p; rfl
  | cons v t ih =>
    intro p
    simp only [filterMoving]
    by_cases hv : v % q = 0
    · simp only [hv, ite_true]
      have hmod : (p + v) % q = p % q := (keeps_iff p v q).2 hv
      obtain ⟨u, hu⟩ := cols_head q (p + v) t
      have h1 : cols q p (v :: t) = (p % q) :: cols q (p + v) t := rfl
      rw [h1, hu]
      simp only [arr]
      have hna : ¬ ((p + v) % q = a ∧ p % q ≠ a) := fun c => c.2 (hmod ▸ c.1)
      simp only [hna, ite_false, Nat.zero_add, ← hu, ← ih (p + v)]
      have hcols_mod : ∀ (l : List Nat) (p1 p2 : Nat), p1 % q = p2 % q → cols q p1 l = cols q p2 l := by
        intro l
        induction l with
        | nil => intro p1 p2 hp; simp [cols, hp]
        | cons x xs ih' =>
          intro p1 p2 hp
          simp only [cols, hp]
          congr 1
          apply ih'
          rw [Nat.add_mod, hp, ← Nat.add_mod]
      rw [hcols_mod (filterMoving q t) (p + v) p hmod]
    · simp only [hv, ite_false]
      obtain ⟨u1, hu1⟩ := cols_head q (p + v) (filterMoving q t)
      obtain ⟨u2, hu2⟩ := cols_head q (p + v) t
      simp only [cols]
      rw [hu1, hu2]
      simp only [arr]
      rw [← hu1, ← hu2, ih (p + v)]

/-- Key pigeonhole lemma for a moving-only step sequence `ms` of odd length `2k + 1` starting at
    `p % q = 0` and ending at `(p + ms.sum) % q ≠ 0`: if `arr 0 (cols q p ms) = k`, then EVERY
    adjacent pair `(ms[2j], ms[2j+1])` sums to `0 mod q`!
    We prove it by directly tracking the count of inverse pairs `(a, b)` with `(a + b) % q = 0`
    among the first `2k` entries of `ms`! -/
def isInvPairList (q : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (a + b) % q = 0 ∧ isInvPairList q rest

theorem odd_mov_all_inv_pairs (q : Nat) :
    ∀ (k : Nat) (ms : List Nat) (p : Nat),
      ms.length = 2 * k + 1 →
      (∀ v ∈ ms, v % q ≠ 0) →
      p % q = 0 →
      (p + ms.sum) % q ≠ 0 →
      arr 0 (cols q p ms) = k →
      isInvPairList q ms := by
  intro k
  induction k with
  | zero =>
    intro ms p hlen _ _ _ _
    match ms with
    | [_] => trivial
    | [] => simp at hlen
    | _ :: _ :: _ => simp at hlen
  | succ k ih =>
    intro ms p hlen hnz hp hsum harr
    match ms with
    | [] => simp at hlen
    | [_] => simp at hlen
    | [_, _] => simp at hlen; omega
    | a :: b :: c :: rest =>
      have ha : a % q ≠ 0 := hnz a (List.mem_cons_self ..)
      have hb : b % q ≠ 0 := hnz b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hpa : (p + a) % q ≠ 0 := by
        rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod]; exact ha
      have hlen_rest : (c :: rest).length = 2 * k + 1 := by
        simp only [List.length_cons] at hlen ⊢; omega
      have hnz_rest : ∀ v ∈ c :: rest, v % q ≠ 0 :=
        fun v hv => hnz v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
      -- Unfold arr 0 on a :: b :: c :: rest
      obtain ⟨u, hu⟩ := cols_head q (p + a + b) (c :: rest)
      have harr_unfold : arr 0 (cols q p (a :: b :: c :: rest)) =
          (if (p + a + b) % q = 0 then 1 else 0) + arr 0 (cols q (p + a + b) (c :: rest)) := by
        have hstep : cols q p (a :: b :: c :: rest) =
            (p % q) :: (p + a) % q :: cols q (p + a + b) (c :: rest) := rfl
        rw [hstep, hu]
        simp only [arr]
        split <;> split <;> split <;> omega
      rw [harr_unfold] at harr
      -- Check whether (p + a + b) % q = 0:
      by_cases hpab : (p + a + b) % q = 0
      · -- Great! Then (a + b) % q = 0 and recurse on (c :: rest)!
        have hab0 : (a + b) % q = 0 := by
          have h1 : (p + (a + b)) % q = 0 := by rw [← Nat.add_assoc]; exact hpab
          rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod] at h1
          exact h1
        simp only [hpab, ite_true] at harr
        have hsum' : (p + a + b + (c :: rest).sum) % q ≠ 0 := by
          simp only [List.sum_cons] at hsum ⊢
          have : p + a + b + (c + rest.sum) = p + (a + (b + (c + rest.sum))) := by omega
          rw [this]; exact hsum
        exact ⟨hab0, ih (c :: rest) (p + a + b) hlen_rest hnz_rest hpab hsum' (by omega)⟩
      · -- Contradiction! If (p + a + b) % q ≠ 0, then starting from (p + a + b) % q ≠ 0
        -- with 2k + 1 moving steps, arr 0 = k + 1 forces the walk to END at 0 (by arr_tight_end)!
        simp only [hpab, ite_false, Nat.zero_add] at harr
        have hkc := keep_cols q (c :: rest) (p + a + b)
        have hzeros_rest : zeros q (c :: rest) = 0 := by
          have : ∀ l : List Nat, (∀ v ∈ l, v % q ≠ 0) → zeros q l = 0 := by
            intro l hl
            induction l with
            | nil => rfl
            | cons x xs ih' =>
              have hx := hl x (List.mem_cons_self ..)
              simp [zeros, hx, ih' (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
          exact this (c :: rest) hnz_rest
        rw [hzeros_rest, hlen_rest] at hkc
        have hmov_rest : mov (cols q (p + a + b) (c :: rest)) = 2 * k + 1 := by omega
        rw [hu] at harr hmov_rest
        have hend := (arr_tight_end 0 u ((p + a + b) % q)).2 hpab (by omega)
        have hlast := listLast_cols q (p + a + b) (c :: rest) u hu
        rw [hend] at hlast
        have hsum0 : (p + (a :: b :: c :: rest).sum) % q = 0 := by
          simp only [List.sum_cons] at hlast ⊢
          have : p + (a + (b + (c + rest.sum))) = p + a + b + (c + rest.sum) := by omega
          rw [this]; exact hlast.symm
        exact absurd hsum0 hsum

/-- On an inverse-pair list `ms` of length `2k + 1`, the count of residues in a set `A` plus
    the count of residues in its complement (modulo `q`) — specifically, for any subset `S`
    of `{1, …, q - 1}` disjoint from `-S`, every pair `(a, b)` with `(a + b) % q = 0` uses
    at most `1` element of `S` iff it uses `1` element of `-S`!
    Even cleaner: for ANY `r` with `1 ≤ r < q`, let `c_r = resCount q r ms` and `c_{q-r} = resCount q (q-r) ms`.
    In `isInvPairList q ms`, each pair `(a, b)` contributes equally to `r` and `q - r`, and the
    single trailing element contributes at most `1`!
    More directly: `countPairs_r ≤ min(c_r, c_{q-r})` (and `2 * countPairs_{q/2} ≤ c_{q/2}`),
    so summing over all `r ∈ {1, …, (q-1)/2}` plus `q/2` gives `k ≤ invPairCap q ms`! -/
def pairCount (q r : Nat) : List Nat → Nat
  | a :: b :: rest =>
    (if a % q = r ∨ b % q = r then 1 else 0) + pairCount q r rest
  | _ => 0

theorem pairCount_le_both (q r : Nat) (hr1 : 1 ≤ r) (hr2 : 2 * r < q) :
    ∀ ms, isInvPairList q ms →
      pairCount q r ms ≤ resCount q r ms ∧ pairCount q r ms ≤ resCount q (q - r) ms
  | [], _ => by simp [pairCount, resCount]
  | [_], _ => by simp [pairCount, resCount]
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have ih := pairCount_le_both q r hr1 hr2 rest hrest
    simp only [pairCount, resCount]
    have hq0 : 0 < q := by omega
    have hiff : a % q = r ↔ b % q = q - r := by
      have ha := Nat.mod_lt a hq0
      have hb := Nat.mod_lt b hq0
      rw [Nat.add_mod] at hab
      constructor
      · intro h
        rw [h] at hab
        have hlt : r + b % q < 2 * q := by omega
        by_cases h1 : r + b % q < q
        · rw [Nat.mod_eq_of_lt h1] at hab; omega
        · have hmod := mod_of_ge_lt (r + b % q) q (by omega) (by omega)
          omega
      · intro h
        rw [h] at hab
        by_cases h1 : a % q + (q - r) < q
        · rw [Nat.mod_eq_of_lt h1] at hab; omega
        · have hmod := mod_of_ge_lt (a % q + (q - r)) q (by omega) (by omega)
          omega
    have hiff2 : b % q = r ↔ a % q = q - r := by
      have hab' : (b + a) % q = 0 := by rw [Nat.add_comm]; exact hab
      have ha := Nat.mod_lt a hq0
      have hb := Nat.mod_lt b hq0
      rw [Nat.add_mod] at hab'
      constructor
      · intro h
        rw [h] at hab'
        by_cases h1 : r + a % q < q
        · rw [Nat.mod_eq_of_lt h1] at hab'; omega
        · have hmod := mod_of_ge_lt (r + a % q) q (by omega) (by omega)
          omega
      · intro h
        rw [h] at hab'
        by_cases h1 : b % q + (q - r) < q
        · rw [Nat.mod_eq_of_lt h1] at hab'; omega
        · have hmod := mod_of_ge_lt (b % q + (q - r)) q (by omega) (by omega)
          omega
    by_cases ha : a % q = r
    · have hb : b % q = q - r := hiff.1 ha
      have h1 : (if a % q = r ∨ b % q = r then 1 else 0) = 1 := by split <;> omega
      have h2 : (if a % q = r then 1 else 0) = 1 := by split <;> omega
      have h3 : (if b % q = q - r then 1 else 0) = 1 := by split <;> omega
      omega
    · by_cases hb : b % q = r
      · have ha' : a % q = q - r := hiff2.1 hb
        have h1 : (if a % q = r ∨ b % q = r then 1 else 0) = 1 := by split <;> omega
        have h2 : (if b % q = r then 1 else 0) = 1 := by split <;> omega
        have h3 : (if a % q = q - r then 1 else 0) = 1 := by split <;> omega
        omega
      · simp [ha, hb]
        omega

/-- Count of half-period pairs `(q/2, q/2)` in an inverse-pair list. -/
def halfPairCount (q : Nat) : List Nat → Nat
  | a :: b :: rest => (if a % q = q / 2 ∧ b % q = q / 2 then 1 else 0) + halfPairCount q rest
  | _ => 0

theorem two_mul_halfPairCount_le (q : Nat) :
    ∀ ms, 2 * halfPairCount q ms ≤ resCount q (q / 2) ms
  | [] => by simp [halfPairCount, resCount]
  | [_] => by simp [halfPairCount, resCount]
  | a :: b :: rest => by
    have ih := two_mul_halfPairCount_le q rest
    simp only [halfPairCount, resCount]
    by_cases ha : a % q = q / 2 <;> by_cases hb : b % q = q / 2 <;> simp [ha, hb] <;> omega

/-- Sum of `pairCount q r ms` for `1 ≤ r ≤ m`. -/
def sumPairCounts (q : Nat) (ms : List Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumPairCounts q ms m + pairCount q (m + 1) ms

theorem sumPairCounts_total (q : Nat) (hq : 2 ≤ q) :
    ∀ ms, isInvPairList q ms → (∀ v ∈ ms, v % q ≠ 0) →
      ms.length / 2 ≤ sumPairCounts q ms ((q - 1) / 2) + (if q % 2 = 0 then halfPairCount q ms else 0)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: rest, ⟨hab, hrest⟩, hnz => by
    have hq0 : 0 < q := by omega
    have ih := sumPairCounts_total q hq rest hrest
      (fun v hv => hnz v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
    have ha0 : a % q ≠ 0 := hnz a (List.mem_cons_self ..)
    have hb0 : b % q ≠ 0 := hnz b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have ha_lt : a % q < q := Nat.mod_lt a hq0
    have hb_lt : b % q < q := Nat.mod_lt b hq0
    -- Helper: sumPairCounts splits off the head pair (a, b)
    have hstep : ∀ m, sumPairCounts q (a :: b :: rest) m =
        sumPairCounts q rest m +
        (sumList (List.range' 1 m) (fun r => if a % q = r ∨ b % q = r then 1 else 0)) := by
      intro m
      induction m with
      | zero => simp [sumPairCounts, sumList]
      | succ m ihm =>
        have hr : List.range' 1 (m + 1) = List.range' 1 m ++ [m + 1] := by
          rw [List.range'_concat]; simp [Nat.add_comm]
        simp only [sumPairCounts, pairCount, ihm, hr, sumList_append, sumList_cons, sumList_nil,
          Nat.add_zero]
        omega
    have hsum_ab : a % q + b % q = q := by
      rw [Nat.add_mod] at hab
      by_cases h1 : a % q + b % q < q
      · rw [Nat.mod_eq_of_lt h1] at hab; omega
      · have hmod := mod_of_ge_lt (a % q + b % q) q (by omega) (by omega)
        omega
    rw [hstep ((q - 1) / 2)]
    simp only [List.length_cons, halfPairCount]
    have hlen2 : (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 := by omega
    rw [hlen2]
    -- Either a % q = q / 2 = b % q (when q is even), or min(a % q, b % q) ∈ [1, (q-1)/2]!
    by_cases hmid : q % 2 = 0 ∧ a % q = q / 2
    · have hbmid : b % q = q / 2 := by omega
      simp only [hmid.1, hmid.2, hbmid, ite_true, and_self] at ih ⊢
      omega
    · have hmin_in : (min (a % q) (b % q)) ∈ List.range' 1 ((q - 1) / 2) := by
        rw [List.mem_range']
        refine ⟨min (a % q) (b % q) - 1, ?_, ?_⟩
        · omega
        · omega
      have hge1 : 1 ≤ sumList (List.range' 1 ((q - 1) / 2))
          (fun r => if a % q = r ∨ b % q = r then 1 else 0) := by
        have hmem := sumList_le_of_mem (List.range' 1 ((q - 1) / 2))
          (fun r => if a % q = r ∨ b % q = r then 1 else 0) hmin_in
        have hor : a % q = min (a % q) (b % q) ∨ b % q = min (a % q) (b % q) := by
          by_cases hle : a % q ≤ b % q
          · left; omega
          · right; omega
        simp only [hor, ite_true] at hmem
        exact hmem
      by_cases hev : q % 2 = 0
      · simp only [hev, ite_true] at ih ⊢; omega
      · simp only [hev, ite_false] at ih ⊢; omega

/-- Maximum inverse-pair matching capacity among the moving residues of `{1, …, n}` mod `q`. -/
def invPairCapAux (q n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => invPairCapAux q n m + min (rangeResCount q (m + 1) n) (rangeResCount q (q - (m + 1)) n)

def invPairCap (q n : Nat) : Nat :=
  invPairCapAux q n ((q - 1) / 2) + if q % 2 = 0 then rangeResCount q (q / 2) n / 2 else 0

/-- **Universal Odd-`M` Inverse-Pair Obstruction Theorem (`q ∤ n`):** For EVERY `q ≥ 2`, `n ≥ 1`,
    and permutation `vs` of `1..n`, if `M = n - n / q = 2k + 1` is odd, `q ∤ n(n + 1)/2`, and
    `invPairCap q n < k`, then `cnt 0 (cols q 0 vs) ≤ n / q + k` — strictly below `1 + Z + ⌊M/2⌋`. -/
theorem no_attain_odd_mov_nonzero_sum (q n k : Nat) (hq : 2 ≤ q)
    (vs : List Nat) (hp : vs.Perm (List.range' 1 n))
    (hodd : n - n / q = 2 * k + 1)
    (hsum : (n * (n + 1) / 2) % q ≠ 0)
    (hcap : invPairCap q n < k) :
    cnt 0 (cols q 0 vs) ≤ n / q + k := by
  have hq0 : 0 < q := by omega
  obtain ⟨u, hu⟩ := cols_head q 0 vs
  have hlen : vs.length = n := by rw [hp.length_eq]; simp
  have hz : zeros q vs = n / q := zeros_eq_div q n hq0 vs hp
  have hkc := keep_cols q vs 0
  have hsplit := cnt_split 0 u (0 % q)
  have hkle := karr_le 0 u (0 % q)
  have hale := arr_le 0 u (0 % q)
  rw [Nat.zero_mod] at hu hsplit hkle hale
  rw [hu] at hkc
  have hmov : mov (0 :: u) = 2 * k + 1 := by omega
  have harr_le : arr 0 (0 :: u) ≤ k := by
    have := hale.1 rfl; omega
  have harr_ne : arr 0 (0 :: u) ≠ k := by
    intro heq
    let ms := filterMoving q vs
    have hms_len : ms.length = 2 * k + 1 := by
      have := filterMoving_length q vs
      dsimp only [ms]; omega
    have hms_nz : ∀ v ∈ ms, v % q ≠ 0 := filterMoving_nonzero q vs
    have hms_sum : (0 + ms.sum) % q ≠ 0 := by
      rw [Nat.zero_add, filterMoving_sum_mod, sum_perm_range' n vs hp]; exact hsum
    have hms_arr : arr 0 (cols q 0 ms) = k := by
      rw [arr_filterMoving, hu]; exact heq
    have hinv := odd_mov_all_inv_pairs q k ms 0 hms_len hms_nz (by simp) hms_sum hms_arr
    have htot := sumPairCounts_total q hq ms hinv hms_nz
    have hlen2 : ms.length / 2 = k := by omega
    rw [hlen2] at htot
    -- Bound sumPairCounts q ms m ≤ invPairCapAux q n m
    have hbound_aux : ∀ m, 2 * m < q → sumPairCounts q ms m ≤ invPairCapAux q n m := by
      intro m hm
      induction m with
      | zero => simp [sumPairCounts, invPairCapAux]
      | succ m ihm =>
        simp only [sumPairCounts, invPairCapAux]
        have h1 := ihm (by omega)
        have h2 := pairCount_le_both q (m + 1) (by omega) hm ms hinv
        have hr1 : resCount q (m + 1) ms = rangeResCount q (m + 1) n := by
          rw [filterMoving_resCount q (m + 1) (by omega), resCount_perm q (m + 1) hp,
              resCount_range' q (m + 1) hq0]
        have hr2 : resCount q (q - (m + 1)) ms = rangeResCount q (q - (m + 1)) n := by
          rw [filterMoving_resCount q (q - (m + 1)) (by omega), resCount_perm q (q - (m + 1)) hp,
              resCount_range' q (q - (m + 1)) hq0]
        omega
    have hb1 := hbound_aux ((q - 1) / 2) (by omega)
    have hb2 : (if q % 2 = 0 then halfPairCount q ms else 0) ≤
        (if q % 2 = 0 then rangeResCount q (q / 2) n / 2 else 0) := by
      by_cases hev : q % 2 = 0
      · simp only [hev, ite_true]
        have hhalf := two_mul_halfPairCount_le q ms
        have hr : resCount q (q / 2) ms = rangeResCount q (q / 2) n := by
          rw [filterMoving_resCount q (q / 2) (by omega), resCount_perm q (q / 2) hp,
              resCount_range' q (q / 2) hq0]
        omega
      · simp [hev]
    unfold invPairCap at hcap
    omega
  rw [hu]
  simp only [ite_true] at hsplit
  omega

/-- Infinite odd-`M` counterexample family at `q = 7, n = 7z + 3` (`n = 3, 10, 17, 24, …`). -/
theorem counterexample_q7_family (z : Nat) (vs : List Nat)
    (hp : vs.Perm (List.range' 1 (7 * z + 3))) :
    cnt 0 (cols 7 0 vs) ≤ 4 * z + 1 ∧
    4 * z + 1 < 1 + (7 * z + 3) / 7 + ((7 * z + 3) - (7 * z + 3) / 7) / 2 := by
  have hodd : (7 * z + 3) - (7 * z + 3) / 7 = 2 * (3 * z + 1) + 1 := by omega
  have hsum : ((7 * z + 3) * (7 * z + 3 + 1) / 2) % 7 ≠ 0 := by
    have hev : ((7 * z + 3) * (7 * z + 4)) % 2 = 0 := by
      by_cases hz : z % 2 = 0
      · have h4 : (7 * z + 4) % 2 = 0 := by omega
        rw [Nat.mul_mod, h4]; simp
      · have h3 : (7 * z + 3) % 2 = 0 := by omega
        rw [Nat.mul_mod, h3]; simp
    have hmul : 2 * ((7 * z + 3) * (7 * z + 4) / 2) = (7 * z + 3) * (7 * z + 4) := by omega
    intro h0
    have hmod2 : (2 * ((7 * z + 3) * (7 * z + 4) / 2)) % 7 = 0 := by
      rw [Nat.mul_mod, h0]
    rw [hmul, Nat.mul_mod] at hmod2
    have h1 : (7 * z + 3) % 7 = 3 := by omega
    have h4 : (7 * z + 4) % 7 = 4 := by omega
    rw [h1, h4] at hmod2
    exact absurd hmod2 (by decide)
  have hcap : invPairCap 7 (7 * z + 3) < 3 * z + 1 := by
    have hdiv : (7 * z + 3) / 7 = z := by omega
    have hmod : (7 * z + 3) % 7 = 3 := by omega
    have hrc : ∀ r, rangeResCount 7 r (7 * z + 3) =
        if r = 0 then z else if r < 7 then z + (if r ≤ 3 then 1 else 0) else 0 := by
      intro r; simp [rangeResCount, hdiv, hmod]
    have hval : invPairCap 7 (7 * z + 3) = 3 * z := by
      simp [invPairCap, invPairCapAux, hrc]
      omega
    omega
  have hle := no_attain_odd_mov_nonzero_sum 7 (7 * z + 3) (3 * z + 1) (by omega) vs hp hodd hsum hcap
  omega

/-- Concrete `q = 7, n = 10` counterexample (`cnt 0 ≤ 5 < 6`). -/
theorem counterexample_q7_n10 (vs : List Nat) (hp : vs.Perm (List.range' 1 10)) :
    cnt 0 (cols 7 0 vs) ≤ 5 :=
  (counterexample_q7_family 1 vs hp).1

/-! ## Section 3: Circulation Polytope `Q_q`, Empirical Extraction (`P_q ⊆ Q_q`), and Constructive Hierholzer Completeness (`Q_q ⊆ P_q`) -/

theorem cols_start_mod (q p : Nat) (vs : List Nat) :
    cols q p vs = cols q (p % q) vs := by
  induction vs generalizing p with
  | nil => simp [cols]
  | cons v rest ih =>
    simp only [cols, Nat.mod_mod]
    congr 1
    rw [ih (p + v), ih (p % q + v), Nat.mod_add_mod]

theorem finSub_finSub_left {q : Nat} (a b : Fin q) : finSub a (finSub a b) = b := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  simp only [finSub]
  by_cases hlt : a.val + q - b.val < q
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : a.val + q - (a.val + q - b.val) = b.val := by omega
    rw [heq, Nat.mod_eq_of_lt hb]
  · rw [mod_of_ge_lt (a.val + q - b.val) q (by omega) (by omega)]
    have heq : a.val + q - (a.val + q - b.val - q) = q + b.val := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hb]

theorem finNeg_finAdd {q : Nat} (i r : Fin q) :
    finNeg (finAdd i r) = finAdd (finNeg i) (finNeg r) := by
  apply Fin.ext
  have hi := i.isLt
  have hr := r.isLt
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  simp only [finNeg, finAdd]
  have h1 : (q - i.val) % q = if i.val = 0 then 0 else q - i.val := by
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp only [h0, ite_false]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (q - r.val) % q = if r.val = 0 then 0 else q - r.val := by
    by_cases h0 : r.val = 0
    · simp [h0]
    · simp only [h0, ite_false]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  by_cases hi0 : i.val = 0 <;> by_cases hr0 : r.val = 0
  · simp [hi0, hr0]
  · simp only [hi0, hr0, ite_true, ite_false, Nat.zero_add, Nat.mod_eq_of_lt hr]
  · simp only [hi0, hr0, ite_true, ite_false, Nat.add_zero, Nat.mod_eq_of_lt hi]
  · simp only [hi0, hr0, ite_false]
    by_cases hlt : i.val + r.val < q
    · rw [Nat.mod_eq_of_lt hlt]
      have hge : q ≤ (q - i.val) + (q - r.val) := by omega
      have hlt2 : (q - i.val) + (q - r.val) < 2 * q := by omega
      rw [mod_of_ge_lt _ q hge hlt2, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [mod_of_ge_lt (i.val + r.val) q (by omega) (by omega)]
      by_cases heq : i.val + r.val = q
      · have hs1 : i.val + r.val - q = 0 := by omega
        have hs2 : q - i.val + (q - r.val) = q := by omega
        rw [hs1, hs2, Nat.sub_zero, Nat.mod_self]
      · have hlt2 : q - i.val + (q - r.val) < q := by omega
        rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega)]
        omega

/-- An integer admissible circulation flow of scale `D` on `ℤ/qℤ` representing a point
    `p / (q * D) ∈ Q_q`:
    - `F i j` is the multiplicity of directed edges `i → j` (`F i i = 0`),
    - `K j` is the multiplicity of keeping (`0 mod q`) steps spent at colour `j`,
    - flow conservation holds at every vertex,
    - every nonzero step `r` has total budget `D`, and keeping steps have total budget `D`,
    - `p j = K j + ∑_i F i j` is the colour count of `j` (summing to `q * D`). -/
structure AdmissibleFlow (q D : Nat) (F : Fin q → Fin q → Nat)
    (K : Fin q → Nat) (p : Fin q → Nat) : Prop where
  diag_zero : ∀ i, F i i = 0
  balance : ∀ i, sumFin (fun j => F j i) = sumFin (fun j => F i j)
  step_budget : ∀ r : Fin q, r.val ≠ 0 → sumFin (fun i => F i (finAdd i r)) = D
  keep_budget : sumFin K = D
  coord_eq : ∀ j, p j = K j + sumFin (fun i => F i j)

/-- A colour profile `p : Fin q → Nat` belongs to the integer-scaled circulation polytope `Q_q(D)`. -/
def InQ (q D : Nat) (p : Fin q → Nat) : Prop :=
  ∃ (F : Fin q → Fin q → Nat) (K : Fin q → Nat), AdmissibleFlow q D F K p

theorem AdmissibleFlow.total_edges {q D : Nat} {F : Fin q → Fin q → Nat}
    {K p : Fin q → Nat} (h : AdmissibleFlow q D F K p) (hq : 0 < q) :
    sumFin (fun j => sumFin (fun i => F i j)) = (q - 1) * D := by
  have h1 : sumFin (fun j => sumFin (fun i => F i j)) =
      sumFin (fun i => sumFin (fun j => F i j)) := (sumFin_swap F).symm
  rw [h1]
  have h2 : ∀ i : Fin q, sumFin (fun j => F i j) = sumFin (fun r => F i (finAdd i r)) := by
    intro i
    exact (sumFin_bij (fun r => finAdd i r) (fun j => finSub j i)
      (fun r => finSub_finAdd_left i r) (fun j => finAdd_finSub_right i j) (fun j => F i j)).symm
  rw [sumFin_eq _ _ h2, sumFin_swap]
  have h3 : ∀ r : Fin q, sumFin (fun i => F i (finAdd i r)) =
      if r = ⟨0, hq⟩ then 0 else D := by
    intro r
    by_cases hr : r = ⟨0, hq⟩
    · subst hr
      simp only [ite_true]
      rw [sumFin_eq _ (fun _ => 0)]
      · exact sumFin_zero
      · intro i; rw [finAdd_zero hq i]; exact h.diag_zero i
    · simp only [hr, ite_false]
      have hne : r.val ≠ 0 := fun hv => hr (Fin.ext hv)
      exact h.step_budget r hne
  rw [sumFin_eq _ _ h3]
  have hsplit : sumFin (fun r : Fin q => (if r = ⟨0, hq⟩ then 0 else D) +
      (if r = ⟨0, hq⟩ then D else 0)) = sumFin (fun _ : Fin q => D) := by
    apply sumFin_eq
    intro r; by_cases hr : r = ⟨0, hq⟩ <;> simp [hr]
  rw [sumFin_add, sumFin_ite_eq ⟨0, hq⟩ D, sumFin_const] at hsplit
  have hqd : (q - 1) * D + D = q * D := by
    cases q with
    | zero => omega
    | succ q' => simp [Nat.succ_mul]
  omega

theorem AdmissibleFlow.sum_coords {q D : Nat} {F : Fin q → Fin q → Nat}
    {K p : Fin q → Nat} (h : AdmissibleFlow q D F K p) (hq : 0 < q) :
    sumFin p = q * D := by
  have h1 : sumFin p = sumFin (fun j => K j + sumFin (fun i => F i j)) :=
    sumFin_eq _ _ h.coord_eq
  rw [h1, sumFin_add, h.keep_budget, h.total_edges hq]
  cases q with
  | zero => omega
  | succ q' => simp [Nat.succ_mul]; omega

/-- Translation invariance of `AdmissibleFlow` under `j ↦ j + s`. -/
theorem AdmissibleFlow.shift {q D : Nat} {F : Fin q → Fin q → Nat}
    {K p : Fin q → Nat} (h : AdmissibleFlow q D F K p) (s : Fin q) :
    AdmissibleFlow q D
      (fun i j => F (finSub i s) (finSub j s))
      (fun j => K (finSub j s))
      (fun j => p (finSub j s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact h.diag_zero (finSub i s)
  · intro i
    have hL := sumFin_bij (fun j => finSub j s) (fun j => finAdd j s)
      (fun j => finAdd_finSub j s) (fun j => finSub_finAdd j s) (fun j => F j (finSub i s))
    have hR := sumFin_bij (fun j => finSub j s) (fun j => finAdd j s)
      (fun j => finAdd_finSub j s) (fun j => finSub_finAdd j s) (fun j => F (finSub i s) j)
    rw [hL, hR]
    exact h.balance (finSub i s)
  · intro r hr
    have hsub : ∀ i : Fin q, finSub (finAdd i r) s = finAdd (finSub i s) r := by
      intro i
      rw [← finAdd_neg_eq_sub, ← finAdd_neg_eq_sub, finAdd_assoc, finAdd_comm r (finNeg s),
          ← finAdd_assoc]
    rw [sumFin_eq _ (fun i => F (finSub i s) (finAdd (finSub i s) r)) (fun i => by rw [hsub i])]
    rw [sumFin_bij (fun i => finSub i s) (fun i => finAdd i s)
      (fun i => finAdd_finSub i s) (fun i => finSub_finAdd i s) (fun i => F i (finAdd i r))]
    exact h.step_budget r hr
  · rw [sumFin_bij (fun j => finSub j s) (fun j => finAdd j s)
      (fun j => finAdd_finSub j s) (fun j => finSub_finAdd j s) K]
    exact h.keep_budget
  · intro j
    rw [sumFin_bij (fun i => finSub i s) (fun i => finAdd i s)
      (fun i => finAdd_finSub i s) (fun i => finSub_finAdd i s) (fun i => F i (finSub j s))]
    exact h.coord_eq (finSub j s)

/-- Reflection invariance of `AdmissibleFlow` under `j ↦ -j`. -/
theorem AdmissibleFlow.neg {q D : Nat} {F : Fin q → Fin q → Nat}
    {K p : Fin q → Nat} (h : AdmissibleFlow q D F K p) :
    AdmissibleFlow q D
      (fun i j => F (finNeg i) (finNeg j))
      (fun j => K (finNeg j))
      (fun j => p (finNeg j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact h.diag_zero (finNeg i)
  · intro i
    have hL := sumFin_bij finNeg finNeg finNeg_finNeg finNeg_finNeg (fun j => F j (finNeg i))
    have hR := sumFin_bij finNeg finNeg finNeg_finNeg finNeg_finNeg (fun j => F (finNeg i) j)
    rw [hL, hR]
    exact h.balance (finNeg i)
  · intro r hr
    rw [sumFin_eq _ (fun i => F (finNeg i) (finAdd (finNeg i) (finNeg r)))
        (fun i => by rw [finNeg_finAdd i r])]
    rw [sumFin_bij finNeg finNeg finNeg_finNeg finNeg_finNeg (fun i => F i (finAdd i (finNeg r)))]
    exact h.step_budget (finNeg r) (fun h0 => hr ((finNeg_val_eq_zero_iff r).1 h0))
  · rw [sumFin_bij finNeg finNeg finNeg_finNeg finNeg_finNeg K]
    exact h.keep_budget
  · intro j
    rw [sumFin_bij finNeg finNeg finNeg_finNeg finNeg_finNeg (fun i => F i (finNeg j))]
    exact h.coord_eq (finNeg j)

/-- Convex/conic addition of admissible flows. -/
theorem AdmissibleFlow.add {q D1 D2 : Nat} {F1 F2 : Fin q → Fin q → Nat}
    {K1 K2 p1 p2 : Fin q → Nat}
    (h1 : AdmissibleFlow q D1 F1 K1 p1) (h2 : AdmissibleFlow q D2 F2 K2 p2) :
    AdmissibleFlow q (D1 + D2)
      (fun i j => F1 i j + F2 i j)
      (fun j => K1 j + K2 j)
      (fun j => p1 j + p2 j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [h1.diag_zero i, h2.diag_zero i]
  · intro i; rw [sumFin_add, sumFin_add, h1.balance i, h2.balance i]
  · intro r hr; rw [sumFin_add, h1.step_budget r hr, h2.step_budget r hr]
  · rw [sumFin_add, h1.keep_budget, h2.keep_budget]
  · intro j; rw [sumFin_add, h1.coord_eq j, h2.coord_eq j]; omega

/-- Scaling of an admissible flow by `m : Nat`. -/
theorem AdmissibleFlow.scale {q D : Nat} {F : Fin q → Fin q → Nat}
    {K p : Fin q → Nat} (h : AdmissibleFlow q D F K p) (m : Nat) :
    AdmissibleFlow q (m * D)
      (fun i j => m * F i j)
      (fun j => m * K j)
      (fun j => m * p j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [h.diag_zero i, Nat.mul_zero]
  · intro i; rw [sumFin_mul_left, sumFin_mul_left, h.balance i]
  · intro r hr; rw [sumFin_mul_left, h.step_budget r hr]
  · rw [sumFin_mul_left, h.keep_budget]
  · intro j; rw [sumFin_mul_left, h.coord_eq j, Nat.mul_add]

/-! ### Empirical flow extraction: unconditional quantitative `P_q ⊆ Q_q` -/

def walkEndFin (q : Nat) (hq : 0 < q) : Fin q → List Nat → Fin q
  | cur, [] => cur
  | cur, v :: rest => walkEndFin q hq (finAdd cur ⟨v % q, Nat.mod_lt v hq⟩) rest

def empFlowAux (q : Nat) (hq : 0 < q) : Fin q → List Nat → Fin q → Fin q → Nat
  | _, [] => fun _ _ => 0
  | cur, v :: rest =>
      let nxt := finAdd cur ⟨v % q, Nat.mod_lt v hq⟩
      if v % q = 0 then empFlowAux q hq cur rest
      else fun a b => (if a = cur ∧ b = nxt then 1 else 0) + empFlowAux q hq nxt rest a b

def empKeepAux (q : Nat) (hq : 0 < q) : Fin q → List Nat → Fin q → Nat
  | _, [] => fun _ => 0
  | cur, v :: rest =>
      let nxt := finAdd cur ⟨v % q, Nat.mod_lt v hq⟩
      if v % q = 0 then fun j => (if j = cur then 1 else 0) + empKeepAux q hq cur rest j
      else empKeepAux q hq nxt rest

theorem empFlowAux_diag (q : Nat) (hq : 0 < q) (cur : Fin q) (vs : List Nat) (i : Fin q) :
    empFlowAux q hq cur vs i i = 0 := by
  induction vs generalizing cur with
  | nil => rfl
  | cons v rest ih =>
    simp only [empFlowAux]
    by_cases hv : v % q = 0
    · simp only [hv, ite_true]; exact ih cur
    · simp only [hv, ite_false]
      have hne : finAdd cur ⟨v % q, Nat.mod_lt v hq⟩ ≠ cur := by
        intro heq
        have h0 := (finAdd_eq_self_iff cur ⟨v % q, Nat.mod_lt v hq⟩).1 heq
        exact hv h0
      have hcond : ¬ (i = cur ∧ i = finAdd cur ⟨v % q, Nat.mod_lt v hq⟩) := by
        rintro ⟨h1, h2⟩; exact hne (h2.symm.trans h1)
      simp only [hcond, ite_false, Nat.zero_add]
      exact ih _

theorem empFlowAux_balance (q : Nat) (hq : 0 < q) (cur : Fin q) (vs : List Nat) (i : Fin q) :
    sumFin (fun j => empFlowAux q hq cur vs j i) + (if i = cur then 1 else 0) =
    sumFin (fun j => empFlowAux q hq cur vs i j) + (if i = walkEndFin q hq cur vs then 1 else 0) := by
  induction vs generalizing cur with
  | nil => simp only [empFlowAux, walkEndFin, sumFin_zero, Nat.zero_add] ; rfl
  | cons v rest ih =>
    simp only [empFlowAux, walkEndFin]
    by_cases hv : v % q = 0
    · simp only [hv, ite_true]
      rw [finAdd_zero hq cur]
      exact ih cur
    · simp only [hv, ite_false]
      let nxt := finAdd cur ⟨v % q, Nat.mod_lt v hq⟩
      have hin : sumFin (fun j => (if j = cur ∧ i = nxt then 1 else 0) +
          empFlowAux q hq nxt rest j i) =
          (if i = nxt then 1 else 0) + sumFin (fun j => empFlowAux q hq nxt rest j i) := by
        rw [sumFin_add]
        have h1 : sumFin (fun j => if j = cur ∧ i = nxt then 1 else 0) =
            if i = nxt then 1 else 0 := by
          by_cases hi : i = nxt
          · rw [hi]
            have heq : (fun j => if j = cur ∧ nxt = nxt then 1 else 0) =
                (fun j => if j = cur then 1 else 0) := by funext j; simp
            rw [heq, sumFin_ite_eq cur 1]; simp
          · simp [hi, sumFin_zero]
        rw [h1]
      have hout : sumFin (fun j => (if i = cur ∧ j = nxt then 1 else 0) +
          empFlowAux q hq nxt rest i j) =
          (if i = cur then 1 else 0) + sumFin (fun j => empFlowAux q hq nxt rest i j) := by
        rw [sumFin_add]
        have h1 : sumFin (fun j => if i = cur ∧ j = nxt then 1 else 0) =
            if i = cur then 1 else 0 := by
          by_cases hi : i = cur
          · rw [hi]
            have heq : (fun j => if cur = cur ∧ j = nxt then 1 else 0) =
                (fun j => if j = nxt then 1 else 0) := by funext j; simp
            rw [heq, sumFin_ite_eq nxt 1]; simp
          · simp [hi, sumFin_zero]
        rw [h1]
      change sumFin (fun j => (if j = cur ∧ i = nxt then 1 else 0) +
          empFlowAux q hq nxt rest j i) + (if i = cur then 1 else 0) =
        sumFin (fun j => (if i = cur ∧ j = nxt then 1 else 0) +
          empFlowAux q hq nxt rest i j) + (if i = walkEndFin q hq nxt rest then 1 else 0)
      rw [hin, hout]
      have hih := ih nxt
      omega

theorem empFlowAux_step (q : Nat) (hq : 0 < q) (cur : Fin q) (vs : List Nat)
    (r : Fin q) (hr : r.val ≠ 0) :
    sumFin (fun i => empFlowAux q hq cur vs i (finAdd i r)) = resCount q r.val vs := by
  induction vs generalizing cur with
  | nil => simp [empFlowAux, resCount, sumFin_zero]
  | cons v rest ih =>
    simp only [empFlowAux, resCount]
    by_cases hv : v % q = 0
    · simp only [hv, ite_true]
      have hne : ¬ (0 = r.val) := fun e => hr e.symm
      simp only [hne, ite_false, Nat.zero_add]
      exact ih cur
    · simp only [hv, ite_false]
      let nxt := finAdd cur ⟨v % q, Nat.mod_lt v hq⟩
      change sumFin (fun i => (if i = cur ∧ finAdd i r = nxt then 1 else 0) +
          empFlowAux q hq nxt rest i (finAdd i r)) =
        (if v % q = r.val then 1 else 0) + resCount q r.val rest
      rw [sumFin_add, ih nxt]
      have h1 : sumFin (fun i => if i = cur ∧ finAdd i r = nxt then 1 else 0) =
          if v % q = r.val then 1 else 0 := by
        have hcond : ∀ i, (i = cur ∧ finAdd i r = nxt) ↔ (i = cur ∧ v % q = r.val) := by
          intro i
          constructor
          · rintro ⟨hi, heq⟩
            refine ⟨hi, ?_⟩
            rw [hi] at heq
            have hstep := congrArg (fun x => finSub x cur) heq
            rw [finSub_finAdd_left, finSub_finAdd_left] at hstep
            exact (congrArg Fin.val hstep).symm
          · rintro ⟨hi, hveq⟩
            refine ⟨hi, ?_⟩
            have hfin : r = ⟨v % q, Nat.mod_lt v hq⟩ := Fin.ext hveq.symm
            rw [hi, hfin]
        have hfun : (fun i => if i = cur ∧ finAdd i r = nxt then 1 else 0) =
            (fun i => if i = cur ∧ v % q = r.val then 1 else 0) := by
          funext i; by_cases h : i = cur ∧ v % q = r.val
          · have h' := (hcond i).2 h; rw [h.1] at h'; simp [h.1, h.2, h'.2]
          · have hn : ¬ (i = cur ∧ finAdd i r = nxt) := fun hc => h ((hcond i).1 hc)
            simp only [h, hn, ite_false]
        rw [hfun]
        by_cases hveq : v % q = r.val
        · simp only [hveq, and_true, ite_true]
          exact sumFin_ite_eq cur 1
        · simp [hveq, sumFin_zero]
      rw [h1]

theorem empKeepAux_sum (q : Nat) (hq : 0 < q) (cur : Fin q) (vs : List Nat) :
    sumFin (empKeepAux q hq cur vs) = resCount q 0 vs := by
  induction vs generalizing cur with
  | nil => simp [empKeepAux, resCount, sumFin_zero]
  | cons v rest ih =>
    simp only [empKeepAux, resCount]
    by_cases hv : v % q = 0
    · simp only [hv, ite_true]
      rw [sumFin_add, sumFin_ite_eq cur 1, ih cur]
    · simp only [hv, ite_false, Nat.zero_add]
      exact ih _

theorem emp_cols_eq (q : Nat) (hq : 0 < q) (cur : Fin q) (vs : List Nat) (j : Fin q) :
    cnt j.val (cols q cur.val vs) =
    (if j = cur then 1 else 0) + empKeepAux q hq cur vs j +
      sumFin (fun i => empFlowAux q hq cur vs i j) := by
  induction vs generalizing cur with
  | nil =>
    simp only [cols, cnt, empKeepAux, empFlowAux, sumFin_zero, Nat.add_zero,
               Nat.mod_eq_of_lt cur.isLt]
    by_cases hj : j = cur
    · rw [hj]; simp
    · have hne : cur.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [hj, hne]
  | cons v rest ih =>
    let nxt := finAdd cur ⟨v % q, Nat.mod_lt v hq⟩
    have hnxt_val : (cur.val + v) % q = nxt.val := by
      simp only [nxt, finAdd]
      rw [Nat.add_mod_mod]
    simp only [cols, cnt, Nat.mod_eq_of_lt cur.isLt]
    rw [cols_start_mod q (cur.val + v) rest, hnxt_val]
    simp only [empKeepAux, empFlowAux]
    by_cases hv : v % q = 0
    · have hnxt_eq : finAdd cur ⟨v % q, Nat.mod_lt v hq⟩ = cur :=
        (finAdd_eq_self_iff cur ⟨v % q, Nat.mod_lt v hq⟩).2 hv
      have hnxt_eq' : nxt = cur := hnxt_eq
      simp only [hv, ite_true, hnxt_eq']
      rw [ih cur]
      by_cases hj : j = cur
      · rw [hj]; simp; omega
      · have hne : cur.val ≠ j.val := fun e => hj (Fin.ext e.symm)
        simp [hj, hne]
    · simp only [hv, ite_false]
      change (if cur.val = j.val then 1 else 0) + cnt j.val (cols q nxt.val rest) =
        (if j = cur then 1 else 0) + empKeepAux q hq nxt rest j +
        sumFin (fun i => (if i = cur ∧ j = nxt then 1 else 0) + empFlowAux q hq nxt rest i j)
      rw [ih nxt, sumFin_add]
      have h1 : sumFin (fun i => if i = cur ∧ j = nxt then 1 else 0) =
          if j = nxt then 1 else 0 := by
        by_cases hj : j = nxt
        · rw [hj]
          have heq : (fun i => if i = cur ∧ nxt = nxt then 1 else 0) =
              (fun i => if i = cur then 1 else 0) := by funext i; simp
          rw [heq, sumFin_ite_eq cur 1]; simp
        · simp [hj, sumFin_zero]
      rw [h1]
      by_cases hj : j = cur
      · rw [hj]; simp; omega
      · have hne : cur.val ≠ j.val := fun e => hj (Fin.ext e.symm)
        simp [hj, hne]; omega

/-- **Quantitative inclusion `P_q ⊆ Q_q` for EVERY `q ≥ 2`, EVERY `n`, and EVERY permutation
    `vs.Perm (List.range' 1 n)` (no divisibility or closed-walk assumption needed):**
    scaling by `q` and adding at most `2` uniform step-`r` cycles per residue produces an exact
    `AdmissibleFlow q (q * (n / q + 2)) F K p` whose coordinates `p j` match `q * cnt j` within `3q`. -/
theorem empirical_in_Q (q n : Nat) (hq : 2 ≤ q) (vs : List Nat)
    (hp : vs.Perm (List.range' 1 n)) :
    ∃ (F : Fin q → Fin q → Nat) (K p : Fin q → Nat),
      AdmissibleFlow q (q * (n / q + 2)) F K p ∧
      ∀ j : Fin q,
        q * cnt j.val (cols q 0 vs) ≤ p j + q ∧
        p j ≤ q * cnt j.val (cols q 0 vs) + 3 * q := by
  have hq0 : 0 < q := by omega
  let p0 : Fin q := ⟨0, hq0⟩
  let F0 := empFlowAux q hq0 p0 vs
  let K0 := empKeepAux q hq0 p0 vs
  let e := walkEndFin q hq0 p0 vs
  let F1 : Fin q → Fin q → Nat := fun a b =>
    F0 a b + (if e ≠ p0 ∧ a = e ∧ b = p0 then 1 else 0)
  have hF1_diag : ∀ i, F1 i i = 0 := by
    intro i
    change empFlowAux q hq0 p0 vs i i + (if e ≠ p0 ∧ i = e ∧ i = p0 then 1 else 0) = 0
    rw [empFlowAux_diag q hq0 p0 vs i, Nat.zero_add]
    split
    · rename_i h; exact absurd (h.2.1.symm.trans h.2.2) h.1
    · rfl
  have hF1_bal : ∀ i, sumFin (fun j => F1 j i) = sumFin (fun j => F1 i j) := by
    intro i
    simp only [F1, sumFin_add]
    have hbal0 : sumFin (fun j => F0 j i) + (if i = p0 then 1 else 0) =
        sumFin (fun j => F0 i j) + (if i = e then 1 else 0) :=
      empFlowAux_balance q hq0 p0 vs i
    by_cases he : e = p0
    · simp only [he, ne_eq, not_true_eq_false, false_and, ite_false, sumFin_zero, Nat.add_zero]
      rw [he] at hbal0
      have heta : sumFin (F0 i) = sumFin (fun j => F0 i j) := rfl
      omega
    · have hL : sumFin (fun j => if e ≠ p0 ∧ j = e ∧ i = p0 then 1 else 0) =
          if i = p0 then 1 else 0 := by
        by_cases hi : i = p0
        · rw [hi]
          have heq : (fun j => if e ≠ p0 ∧ j = e ∧ p0 = p0 then 1 else 0) =
              (fun j => if j = e then 1 else 0) := by funext j; simp [he]
          rw [heq, sumFin_ite_eq e 1]; simp
        · simp [hi, sumFin_zero]
      have hR : sumFin (fun j => if e ≠ p0 ∧ i = e ∧ j = p0 then 1 else 0) =
          if i = e then 1 else 0 := by
        by_cases hi : i = e
        · rw [hi]
          have heq : (fun j => if e ≠ p0 ∧ e = e ∧ j = p0 then 1 else 0) =
              (fun j => if j = p0 then 1 else 0) := by funext j; simp [he]
          rw [heq, sumFin_ite_eq p0 1]; simp
        · simp [hi, sumFin_zero]
      rw [hL, hR]; exact hbal0
  have hF1_step_le : ∀ r : Fin q, r.val ≠ 0 →
      sumFin (fun i => F1 i (finAdd i r)) ≤ n / q + 2 := by
    intro r hr
    simp only [F1, sumFin_add]
    have hstep0 : sumFin (fun i => F0 i (finAdd i r)) = rangeResCount q r.val n := by
      rw [empFlowAux_step q hq0 p0 vs r hr, resCount_perm q r.val hp, resCount_range' q r.val hq0]
    rw [hstep0]
    have hrc : rangeResCount q r.val n ≤ n / q + 1 := by
      unfold rangeResCount
      have hlt := r.isLt; simp only [hr, hlt, ite_false, ite_true]; split <;> omega
    have h1 : sumFin (fun i => if e ≠ p0 ∧ i = e ∧ finAdd i r = p0 then 1 else 0) ≤ 1 := by
      have hle : sumFin (fun i => if e ≠ p0 ∧ i = e ∧ finAdd i r = p0 then 1 else 0) ≤
          sumFin (fun i => if i = e then 1 else 0) := by
        apply sumFin_le; intro i; split <;> split <;> omega
      rw [sumFin_ite_eq e 1] at hle; exact hle
    omega
  let gap : Fin q → Nat := fun r =>
    if r.val = 0 then 0 else (n / q + 2) - sumFin (fun i => F1 i (finAdd i r))
  have hgap_le : ∀ r : Fin q, gap r ≤ 2 := by
    intro r
    simp only [gap]
    by_cases hr : r.val = 0
    · simp [hr]
    · simp only [hr, ite_false]
      have hge : n / q ≤ sumFin (fun i => F1 i (finAdd i r)) := by
        simp only [F1, sumFin_add]
        have hstep0 : sumFin (fun i => F0 i (finAdd i r)) = rangeResCount q r.val n := by
          rw [empFlowAux_step q hq0 p0 vs r hr, resCount_perm q r.val hp, resCount_range' q r.val hq0]
        rw [hstep0]
        unfold rangeResCount
        have hlt := r.isLt; simp only [hr, hlt, ite_false, ite_true]; split <;> omega
      omega
  let F : Fin q → Fin q → Nat := fun i j => q * F1 i j + gap (finSub j i)
  let K : Fin q → Nat := fun j => q * K0 j + 2
  let p : Fin q → Nat := fun j => K j + sumFin (fun i => F i j)
  refine ⟨F, K, p, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, fun _ => rfl⟩
    · intro i
      simp only [F, hF1_diag i, Nat.mul_zero, Nat.zero_add, gap, finSub_self i, ite_true]
    · intro i
      simp only [F, sumFin_add, sumFin_mul_left, hF1_bal i]
      have hL : sumFin (fun j => gap (finSub i j)) = sumFin gap :=
        sumFin_bij (fun j => finSub i j) (fun r => finSub i r)
          (fun j => finSub_finSub_left i j) (fun r => finSub_finSub_left i r) gap
      have hR : sumFin (fun j => gap (finSub j i)) = sumFin gap :=
        sumFin_bij (fun j => finSub j i) (fun r => finAdd i r)
          (fun j => finAdd_finSub_right i j) (fun r => finSub_finAdd_left i r) gap
      rw [hL, hR]
    · intro r hr
      simp only [F, sumFin_add, sumFin_mul_left]
      have hsub : ∀ i : Fin q, gap (finSub (finAdd i r) i) = gap r := by
        intro i; rw [finSub_finAdd_left]
      rw [sumFin_eq _ (fun _ => gap r) hsub, sumFin_const]
      simp only [gap, hr, ite_false]
      have hle := hF1_step_le r hr
      rw [← Nat.mul_add]
      congr 1; omega
    · simp only [K, sumFin_add, sumFin_mul_left, sumFin_const]
      have hKsum : sumFin K0 = n / q := by
        rw [empKeepAux_sum q hq0 p0 vs, resCount_perm q 0 hp, resCount_range' q 0 hq0]
        simp [rangeResCount]
      rw [hKsum, Nat.mul_add]
  · intro j
    have hcnt : cnt j.val (cols q 0 vs) =
        (if j = p0 then 1 else 0) + K0 j + sumFin (fun i => F0 i j) :=
      emp_cols_eq q hq0 p0 vs j
    have hF_in : sumFin (fun i => F i j) =
        q * sumFin (fun i => F1 i j) + sumFin gap := by
      simp only [F, sumFin_add, sumFin_mul_left]
      congr 1
      exact sumFin_bij (fun i => finSub j i) (fun r => finSub j r)
        (fun i => finSub_finSub_left j i) (fun r => finSub_finSub_left j r) gap
    have hF1_in : sumFin (fun i => F1 i j) =
        sumFin (fun i => F0 i j) + (if e ≠ p0 ∧ j = p0 then 1 else 0) := by
      simp only [F1, sumFin_add]
      congr 1
      by_cases hj : e ≠ p0 ∧ j = p0
      · have heq : (fun i => if e ≠ p0 ∧ i = e ∧ j = p0 then 1 else 0) =
            (fun i => if i = e then 1 else 0) := by funext i; simp [hj.1, hj.2]
        rw [heq, sumFin_ite_eq e 1]; simp [hj]
      · have heq : (fun i => if e ≠ p0 ∧ i = e ∧ j = p0 then 1 else 0) = (fun _ => 0) := by
          funext i; split
          · rename_i h; exact absurd ⟨h.1, h.2.2⟩ hj
          · rfl
        rw [heq, sumFin_zero]; simp [hj]
    have hgap_sum : sumFin gap ≤ 2 * (q - 1) := by
      have hle : sumFin gap ≤ sumFin (fun r : Fin q => if r = p0 then 0 else 2) := by
        apply sumFin_le; intro r
        by_cases hr : r = p0
        · rw [hr]; simp [gap, p0]
        · simp only [hr, ite_false]; exact hgap_le r
      have htot : sumFin (fun r : Fin q => (if r = p0 then 0 else 2) + (if r = p0 then 2 else 0)) =
          sumFin (fun _ : Fin q => 2) := by
        apply sumFin_eq; intro r; by_cases hr : r = p0 <;> simp [hr]
      rw [sumFin_add, sumFin_ite_eq p0 2, sumFin_const] at htot
      omega
    have hp_eq : p j = q * K0 j + 2 + q * sumFin (fun i => F0 i j) +
        q * (if e ≠ p0 ∧ j = p0 then 1 else 0) + sumFin gap := by
      simp only [p, K, hF_in, hF1_in, Nat.mul_add]; omega
    have hqcnt : q * cnt j.val (cols q 0 vs) =
        q * (if j = p0 then 1 else 0) + q * K0 j + q * sumFin (fun i => F0 i j) := by
      rw [hcnt, Nat.mul_add, Nat.mul_add]
    have h1 : q * (if j = p0 then 1 else 0) ≤ q := by split <;> omega
    have h2 : q * (if e ≠ p0 ∧ j = p0 then 1 else 0) ≤ q := by split <;> omega
    omega

/-! ### Constructive Hierholzer Eulerian Circuit Theorem on `Fin q` -/

def walkLast {q : Nat} : Fin q → List (Fin q) → Fin q
  | v, [] => v
  | _, u :: rest => walkLast u rest

def walkEdgeCount {q : Nat} : Fin q → List (Fin q) → Fin q → Fin q → Nat
  | _, [] => fun _ _ => 0
  | v, u :: rest => fun a b => (if a = v ∧ b = u then 1 else 0) + walkEdgeCount u rest a b

theorem walkLast_append {q : Nat} (v : Fin q) (w1 w2 : List (Fin q)) :
    walkLast v (w1 ++ w2) = walkLast (walkLast v w1) w2 := by
  induction w1 generalizing v with
  | nil => rfl
  | cons u rest ih => simp only [List.cons_append, walkLast, ih]

theorem walkEdgeCount_append {q : Nat} (v : Fin q) (w1 w2 : List (Fin q)) (a b : Fin q) :
    walkEdgeCount v (w1 ++ w2) a b =
    walkEdgeCount v w1 a b + walkEdgeCount (walkLast v w1) w2 a b := by
  induction w1 generalizing v with
  | nil => simp [walkEdgeCount, walkLast]
  | cons u rest ih => simp only [List.cons_append, walkEdgeCount, walkLast, ih]; omega

theorem walkEdgeCount_balance {q : Nat} (v : Fin q) (w : List (Fin q)) (i : Fin q) :
    sumFin (fun j => walkEdgeCount v w j i) + (if i = v then 1 else 0) =
    sumFin (fun j => walkEdgeCount v w i j) + (if i = walkLast v w then 1 else 0) := by
  induction w generalizing v with
  | nil => simp only [walkEdgeCount, walkLast, sumFin_zero, Nat.zero_add]; rfl
  | cons u rest ih =>
    simp only [walkEdgeCount, walkLast, sumFin_add]
    have hL : sumFin (fun j => if j = v ∧ i = u then 1 else 0) = if i = u then 1 else 0 := by
      by_cases hi : i = u
      · rw [hi]
        have heq : (fun j => if j = v ∧ u = u then 1 else 0) =
            (fun j => if j = v then 1 else 0) := by funext j; simp
        rw [heq, sumFin_ite_eq v 1]; simp
      · simp [hi, sumFin_zero]
    have hR : sumFin (fun j => if i = v ∧ j = u then 1 else 0) = if i = v then 1 else 0 := by
      by_cases hi : i = v
      · rw [hi]
        have heq : (fun j => if v = v ∧ j = u then 1 else 0) =
            (fun j => if j = u then 1 else 0) := by funext j; simp
        rw [heq, sumFin_ite_eq u 1]; simp
      · simp [hi, sumFin_zero]
    rw [hL, hR]
    have hih := ih u
    calc (if i = u then 1 else 0) + sumFin (fun j => walkEdgeCount u rest j i) + (if i = v then 1 else 0)
        = (sumFin (fun j => walkEdgeCount u rest j i) + (if i = u then 1 else 0)) + (if i = v then 1 else 0) := by
            rw [Nat.add_comm (if i = u then 1 else 0)]
      _ = (sumFin (fun j => walkEdgeCount u rest i j) + (if i = walkLast u rest then 1 else 0)) + (if i = v then 1 else 0) := by
            rw [hih]
      _ = (if i = v then 1 else 0) + sumFin (fun j => walkEdgeCount u rest i j) + (if i = walkLast u rest then 1 else 0) := by
            omega

theorem walkEdgeCount_mem {q : Nat} (v : Fin q) (w : List (Fin q)) (a b : Fin q)
    (h : 0 < walkEdgeCount v w a b) :
    (a = v ∨ a ∈ w) ∧ (b = v ∨ b ∈ w) := by
  induction w generalizing v with
  | nil => simp [walkEdgeCount] at h
  | cons u rest ih =>
    simp only [walkEdgeCount] at h
    by_cases he : a = v ∧ b = u
    · exact ⟨Or.inl he.1, Or.inr (he.2 ▸ List.mem_cons_self ..)⟩
    · simp only [he, ite_false, Nat.zero_add] at h
      obtain ⟨ha, hb⟩ := ih u h
      constructor
      · cases ha with
        | inl h1 => exact Or.inr (h1 ▸ List.mem_cons_self ..)
        | inr h2 => exact Or.inr (List.mem_cons_of_mem _ h2)
      · cases hb with
        | inl h1 => exact Or.inr (h1 ▸ List.mem_cons_self ..)
        | inr h2 => exact Or.inr (List.mem_cons_of_mem _ h2)

/-- Splice a closed walk `(u, c)` into `(v, w)` at the first occurrence of `u`. -/
def spliceWalk {q : Nat} (u : Fin q) (c : List (Fin q)) : Fin q → List (Fin q) → List (Fin q)
  | v, [] => if v = u then c else []
  | v, x :: xs => if v = u then c ++ (x :: xs) else x :: spliceWalk u c x xs

theorem spliceWalk_last {q : Nat} (u : Fin q) (c : List (Fin q)) (hc : walkLast u c = u)
    (v : Fin q) (w : List (Fin q)) :
    walkLast v (spliceWalk u c v w) = walkLast v w := by
  induction w generalizing v with
  | nil =>
    simp only [spliceWalk]
    by_cases hv : v = u
    · rw [hv]; simp [hc, walkLast]
    · simp [hv, walkLast]
  | cons x xs ih =>
    simp only [spliceWalk]
    by_cases hv : v = u
    · rw [hv]; simp only [ite_true, walkLast_append, hc]
    · simp only [hv, ite_false, walkLast]; exact ih x

theorem spliceWalk_edges {q : Nat} (u : Fin q) (c : List (Fin q)) (hc : walkLast u c = u)
    (v : Fin q) (w : List (Fin q)) (hvis : u = v ∨ u ∈ w) (a b : Fin q) :
    walkEdgeCount v (spliceWalk u c v w) a b =
    walkEdgeCount v w a b + walkEdgeCount u c a b := by
  induction w generalizing v with
  | nil =>
    have huv : v = u := by
      cases hvis with
      | inl h => exact h.symm
      | inr h => cases h
    rw [huv]
    simp [spliceWalk, walkEdgeCount]
  | cons x xs ih =>
    simp only [spliceWalk]
    by_cases hv : v = u
    · rw [hv]
      simp only [ite_true, walkEdgeCount_append, hc]
      omega
    · simp only [hv, ite_false, walkEdgeCount]
      have hvis' : u = x ∨ u ∈ xs := by
        cases hvis with
        | inl h => exact absurd h.symm hv
        | inr h =>
          cases h with
          | head => exact Or.inl rfl
          | tail _ h2 => exact Or.inr h2
      rw [ih x hvis']
      omega

def totalEdges {q : Nat} (F : Fin q → Fin q → Nat) : Nat :=
  sumFin (fun i => sumFin (fun j => F i j))

/-- Subtract one directed edge `(u, v)` from a multigraph `R`. -/
def decEdge {q : Nat} (R : Fin q → Fin q → Nat) (u v : Fin q) : Fin q → Fin q → Nat :=
  fun a b => if a = u ∧ b = v then R a b - 1 else R a b

theorem decEdge_le {q : Nat} (R : Fin q → Fin q → Nat) (u v a b : Fin q) :
    decEdge R u v a b ≤ R a b := by
  simp only [decEdge]; split <;> omega

theorem decEdge_add_one {q : Nat} (R : Fin q → Fin q → Nat) (u v : Fin q) (hpos : 0 < R u v)
    (a b : Fin q) :
    (if a = u ∧ b = v then 1 else 0) + decEdge R u v a b = R a b := by
  simp only [decEdge]
  by_cases h : a = u ∧ b = v
  · obtain ⟨rfl, rfl⟩ := h; simp only [and_self, ite_true]; omega
  · simp [h]

theorem decEdge_totalEdges {q : Nat} (R : Fin q → Fin q → Nat) (u v : Fin q) (hpos : 0 < R u v) :
    totalEdges (decEdge R u v) + 1 = totalEdges R := by
  have hrow : ∀ a : Fin q, sumFin (fun b => decEdge R u v a b) + (if a = u then 1 else 0) =
      sumFin (fun b => R a b) := by
    intro a
    by_cases ha : a = u
    · rw [ha]
      simp only [ite_true]
      have hsum : sumFin (fun b => (if b = v then 1 else 0) + decEdge R u v u b) =
          sumFin (fun b => R u b) := by
        apply sumFin_eq; intro b
        have h1 := decEdge_add_one R u v hpos u b
        by_cases hb : b = v
        · rw [hb] at h1 ⊢; simp at h1 ⊢; exact h1
        · simp [hb] at h1 ⊢; exact h1
      rw [sumFin_add, sumFin_ite_eq v 1, Nat.add_comm] at hsum
      exact hsum
    · simp only [ha, ite_false, Nat.add_zero]
      apply sumFin_eq; intro b; simp [decEdge, ha]
  unfold totalEdges
  have htot : sumFin (fun a => sumFin (fun b => decEdge R u v a b) + (if a = u then 1 else 0)) =
      sumFin (fun a => sumFin (fun b => R a b)) := sumFin_eq _ _ hrow
  rw [sumFin_add, sumFin_ite_eq u 1] at htot
  exact htot

theorem decEdge_indeg {q : Nat} (R : Fin q → Fin q → Nat) (u v : Fin q) (hpos : 0 < R u v)
    (i : Fin q) :
    sumFin (fun j => decEdge R u v j i) + (if i = v then 1 else 0) = sumFin (fun j => R j i) := by
  by_cases hi : i = v
  · rw [hi]
    simp only [ite_true]
    have hsum : sumFin (fun j => (if j = u then 1 else 0) + decEdge R u v j v) =
        sumFin (fun j => R j v) := by
      apply sumFin_eq; intro j
      have h1 := decEdge_add_one R u v hpos j v
      by_cases hj : j = u
      · rw [hj] at h1 ⊢; simp at h1 ⊢; exact h1
      · simp [hj] at h1 ⊢; exact h1
    rw [sumFin_add, sumFin_ite_eq u 1, Nat.add_comm] at hsum
    exact hsum
  · simp only [hi, ite_false, Nat.add_zero]
    apply sumFin_eq; intro j; simp [decEdge, hi]

theorem decEdge_outdeg {q : Nat} (R : Fin q → Fin q → Nat) (u v : Fin q) (hpos : 0 < R u v)
    (i : Fin q) :
    sumFin (fun j => decEdge R u v i j) + (if i = u then 1 else 0) = sumFin (fun j => R i j) := by
  by_cases hi : i = u
  · rw [hi]
    simp only [ite_true]
    have hsum : sumFin (fun j => (if j = v then 1 else 0) + decEdge R u v u j) =
        sumFin (fun j => R u j) := by
      apply sumFin_eq; intro j
      have h1 := decEdge_add_one R u v hpos u j
      by_cases hj : j = v
      · rw [hj] at h1 ⊢; simp at h1 ⊢; exact h1
      · simp [hj] at h1 ⊢; exact h1
    rw [sumFin_add, sumFin_ite_eq v 1, Nat.add_comm] at hsum
    exact hsum
  · simp only [hi, ite_false, Nat.add_zero]
    apply sumFin_eq; intro j; simp [decEdge, hi]

/-- Extend an open trail `(cur →* target)` in a graph `R` balanced except at `(target, cur)` until
    it closes at `target`. -/
theorem extend_to_target {q : Nat} (fuel : Nat) (target cur : Fin q) (R : Fin q → Fin q → Nat)
    (hfuel : totalEdges R ≤ fuel)
    (hbal : ∀ i, sumFin (fun j => R j i) + (if i = cur then 1 else 0) =
                 sumFin (fun j => R i j) + (if i = target then 1 else 0)) :
    ∃ w : List (Fin q), walkLast cur w = target ∧ ∀ a b, walkEdgeCount cur w a b ≤ R a b := by
  induction fuel generalizing cur R with
  | zero =>
    by_cases hct : cur = target
    · exact ⟨[], by simp [walkLast, hct], fun _ _ => Nat.zero_le _⟩
    · have hcur := hbal cur
      simp only [ite_true, hct, ite_false, Nat.add_zero] at hcur
      have hout : 0 < sumFin (fun j => R cur j) := by omega
      have htot : sumFin (fun j => R cur j) ≤ totalEdges R :=
        sumFin_le_elem (fun i => sumFin (fun j => R i j)) cur
      omega
  | succ fuel ih =>
    by_cases hct : cur = target
    · exact ⟨[], by simp [walkLast, hct], fun _ _ => Nat.zero_le _⟩
    · have hcur := hbal cur
      simp only [ite_true, hct, ite_false, Nat.add_zero] at hcur
      have hout : 0 < sumFin (fun j => R cur j) := by omega
      obtain ⟨nxt, hpos⟩ := (sumFin_pos_iff (fun j => R cur j)).1 hout
      have htot' : totalEdges (decEdge R cur nxt) ≤ fuel := by
        have := decEdge_totalEdges R cur nxt hpos; omega
      have hbal' : ∀ i, sumFin (fun j => decEdge R cur nxt j i) + (if i = nxt then 1 else 0) =
          sumFin (fun j => decEdge R cur nxt i j) + (if i = target then 1 else 0) := by
        intro i
        have hi_in := decEdge_indeg R cur nxt hpos i
        have hi_out := decEdge_outdeg R cur nxt hpos i
        have hi_bal := hbal i
        omega
      obtain ⟨w', hlast', hle'⟩ := ih nxt (decEdge R cur nxt) htot' hbal'
      refine ⟨nxt :: w', by simpa [walkLast] using hlast', fun a b => ?_⟩
      simp only [walkEdgeCount]
      have hle_ab := hle' a b
      have hadd := decEdge_add_one R cur nxt hpos a b
      omega

/-- Extract a nonempty closed trail starting at `u` from any balanced multigraph `R` with
    positive out-degree at `u`. -/
theorem extract_closed_trail {q : Nat} (R : Fin q → Fin q → Nat) (u : Fin q)
    (hbal : ∀ i, sumFin (fun j => R j i) = sumFin (fun j => R i j))
    (hout : 0 < sumFin (fun j => R u j)) :
    ∃ c : List (Fin q), c ≠ [] ∧ walkLast u c = u ∧
      (∀ a b, walkEdgeCount u c a b ≤ R a b) ∧
      totalEdges (fun a b => R a b - walkEdgeCount u c a b) < totalEdges R := by
  obtain ⟨nxt, hpos⟩ := (sumFin_pos_iff (fun j => R u j)).1 hout
  have hbal' : ∀ i, sumFin (fun j => decEdge R u nxt j i) + (if i = nxt then 1 else 0) =
      sumFin (fun j => decEdge R u nxt i j) + (if i = u then 1 else 0) := by
    intro i
    have hi_in := decEdge_indeg R u nxt hpos i
    have hi_out := decEdge_outdeg R u nxt hpos i
    have hi_bal := hbal i
    omega
  obtain ⟨w', hlast', hle'⟩ :=
    extend_to_target (totalEdges (decEdge R u nxt)) u nxt (decEdge R u nxt) (Nat.le_refl _) hbal'
  refine ⟨nxt :: w', List.cons_ne_nil _ _, by simpa [walkLast] using hlast', ?_, ?_⟩
  · intro a b
    simp only [walkEdgeCount]
    have hle_ab := hle' a b
    have hadd := decEdge_add_one R u nxt hpos a b
    omega
  · have hle_sub : ∀ a b, R a b - walkEdgeCount u (nxt :: w') a b ≤ decEdge R u nxt a b := by
      intro a b
      simp only [walkEdgeCount]
      have hadd := decEdge_add_one R u nxt hpos a b
      omega
    have htot_le : totalEdges (fun a b => R a b - walkEdgeCount u (nxt :: w') a b) ≤
        totalEdges (decEdge R u nxt) := by
      unfold totalEdges
      exact sumFin_le _ _ (fun a => sumFin_le _ _ (fun b => hle_sub a b))
    have hdec := decEdge_totalEdges R u nxt hpos
    omega

/-- **Constructive Hierholzer Eulerian Circuit Theorem:**
    every balanced directed multigraph `F` on `Fin q` that is weakly connected from `v0` onto
    all vertices with positive out-degree admits a closed Eulerian circuit `(v0, w)` whose edge
    multiplicities equal `F` identically. -/
theorem hierholzer_circuit {q : Nat} (F : Fin q → Fin q → Nat) (v0 : Fin q)
    (hbal : ∀ i, sumFin (fun j => F j i) = sumFin (fun j => F i j))
    (hconn : ∀ S : Fin q → Prop, S v0 →
      (∀ a b, 0 < F a b → (S a ↔ S b)) →
      ∀ u, 0 < sumFin (fun b => F u b) → S u) :
    ∃ w : List (Fin q), walkLast v0 w = v0 ∧ ∀ a b, walkEdgeCount v0 w a b = F a b := by
  have haux : ∀ (fuel : Nat) (w : List (Fin q)),
      walkLast v0 w = v0 →
      (∀ a b, walkEdgeCount v0 w a b ≤ F a b) →
      totalEdges (fun a b => F a b - walkEdgeCount v0 w a b) ≤ fuel →
      ∃ w' : List (Fin q), walkLast v0 w' = v0 ∧ ∀ a b, walkEdgeCount v0 w' a b = F a b := by
    intro fuel
    induction fuel with
    | zero =>
      intro w hlast hle hrem
      refine ⟨w, hlast, fun a b => ?_⟩
      have h1 : F a b - walkEdgeCount v0 w a b ≤ sumFin (fun j => F a j - walkEdgeCount v0 w a j) :=
        sumFin_le_elem (fun j => F a j - walkEdgeCount v0 w a j) b
      have h2 : sumFin (fun j => F a j - walkEdgeCount v0 w a j) ≤
          totalEdges (fun x y => F x y - walkEdgeCount v0 w x y) :=
        sumFin_le_elem (fun i => sumFin (fun j => F i j - walkEdgeCount v0 w i j)) a
      have hle_ab := hle a b
      omega
    | succ fuel ih =>
      intro w hlast hle hrem
      by_cases hzero : totalEdges (fun a b => F a b - walkEdgeCount v0 w a b) = 0
      · exact ih w hlast hle (by omega)
      · have hpos_tot : 0 < totalEdges (fun a b => F a b - walkEdgeCount v0 w a b) := by omega
        -- The residual graph is balanced because `F` is balanced and `(v0, w)` is closed.
        have hrem_bal : ∀ i, sumFin (fun j => F j i - walkEdgeCount v0 w j i) =
            sumFin (fun j => F i j - walkEdgeCount v0 w i j) := by
          intro i
          have hw_bal := walkEdgeCount_balance v0 w i
          rw [hlast] at hw_bal
          have hin_sum : sumFin (fun j => walkEdgeCount v0 w j i + (F j i - walkEdgeCount v0 w j i)) =
              sumFin (fun j => F j i) :=
            sumFin_eq _ _ (fun j => by have := hle j i; omega)
          have hout_sum : sumFin (fun j => walkEdgeCount v0 w i j + (F i j - walkEdgeCount v0 w i j)) =
              sumFin (fun j => F i j) :=
            sumFin_eq _ _ (fun j => by have := hle i j; omega)
          rw [sumFin_add] at hin_sum hout_sum
          have hF := hbal i
          have heta : sumFin (walkEdgeCount v0 w i) = sumFin (fun j => walkEdgeCount v0 w i j) := rfl
          have hetaF : sumFin (F i) = sumFin (fun j => F i j) := rfl
          omega
        -- Find a vertex `u` on `(v0, w)` with positive outgoing residual degree.
        have hex : ∃ u : Fin q, (u = v0 ∨ u ∈ w) ∧
            0 < sumFin (fun b => F u b - walkEdgeCount v0 w u b) := by
          apply Classical.byContradiction
          intro hno
          let S : Fin q → Prop := fun z => z = v0 ∨ z ∈ w
          have hS0 : S v0 := Or.inl rfl
          have hnoS : ∀ u, S u → sumFin (fun b => F u b - walkEdgeCount v0 w u b) = 0 := by
            intro u hSu
            apply Classical.byContradiction
            intro hnz
            exact hno ⟨u, hSu, by omega⟩
          have hrem_zero_out : ∀ a b, S a → F a b - walkEdgeCount v0 w a b = 0 := by
            intro a b hSa
            have h1 := sumFin_le_elem (fun j => F a j - walkEdgeCount v0 w a j) b
            have h2 := hnoS a hSa
            omega
          have hrem_zero_in : ∀ a b, S b → F a b - walkEdgeCount v0 w a b = 0 := by
            intro a b hSb
            have h1 := sumFin_le_elem (fun i => F i b - walkEdgeCount v0 w i b) a
            have h2 : sumFin (fun i => F i b - walkEdgeCount v0 w i b) = 0 := by
              rw [hrem_bal b]; exact hnoS b hSb
            omega
          have hclosed : ∀ a b, 0 < F a b → (S a ↔ S b) := by
            intro a b hFab
            by_cases hw : 0 < walkEdgeCount v0 w a b
            · obtain ⟨hSa, hSb⟩ := walkEdgeCount_mem v0 w a b hw
              exact ⟨fun _ => hSb, fun _ => hSa⟩
            · have hrem_ab : 0 < F a b - walkEdgeCount v0 w a b := by omega
              exact ⟨fun hSa => absurd (hrem_zero_out a b hSa) (by omega),
                     fun hSb => absurd (hrem_zero_in a b hSb) (by omega)⟩
          obtain ⟨u, hu_out⟩ :=
            (sumFin_pos_iff (fun i => sumFin (fun j => F i j - walkEdgeCount v0 w i j))).1 hpos_tot
          have hFu : 0 < sumFin (fun b => F u b) := by
            have hle_u : sumFin (fun b => F u b - walkEdgeCount v0 w u b) ≤ sumFin (fun b => F u b) :=
              sumFin_le _ _ (fun b => by omega)
            omega
          have hSu : S u := hconn S hS0 hclosed u hFu
          have := hnoS u hSu
          omega
        obtain ⟨u, hvis, hout_u⟩ := hex
        obtain ⟨c, _, hc_last, hc_le, hc_drop⟩ :=
          extract_closed_trail (fun a b => F a b - walkEdgeCount v0 w a b) u hrem_bal hout_u
        let w1 := spliceWalk u c v0 w
        have hlast1 : walkLast v0 w1 = v0 := by
          dsimp [w1]; rw [spliceWalk_last u c hc_last v0 w, hlast]
        have hle1 : ∀ a b, walkEdgeCount v0 w1 a b ≤ F a b := by
          intro a b
          dsimp [w1]; rw [spliceWalk_edges u c hc_last v0 w hvis a b]
          have h1 := hle a b
          have h2 := hc_le a b
          omega
        have hrem1_eq : (fun a b => F a b - walkEdgeCount v0 w1 a b) =
            (fun a b => (F a b - walkEdgeCount v0 w a b) - walkEdgeCount u c a b) := by
          funext a b
          dsimp [w1]
          rw [spliceWalk_edges u c hc_last v0 w hvis a b]
          omega
        have hrem1_le : totalEdges (fun a b => F a b - walkEdgeCount v0 w1 a b) ≤ fuel := by
          rw [hrem1_eq]; omega
        exact ih w1 hlast1 hle1 hrem1_le
  exact haux (totalEdges F) [] rfl (fun _ _ => Nat.zero_le _) (by
    have heq : (fun a b => F a b - walkEdgeCount v0 [] a b) = F := by
      funext a b; simp [walkEdgeCount]
    rw [heq]; exact Nat.le_refl _)

/-- Strictly positive off-diagonal balanced multigraphs are automatically Eulerian. -/
theorem hierholzer_pos {q : Nat} (F : Fin q → Fin q → Nat) (v0 : Fin q)
    (hbal : ∀ i, sumFin (fun j => F j i) = sumFin (fun j => F i j))
    (hpos : ∀ i j, i ≠ j → 0 < F i j) :
    ∃ w : List (Fin q), walkLast v0 w = v0 ∧ ∀ a b, walkEdgeCount v0 w a b = F a b := by
  apply hierholzer_circuit F v0 hbal
  intro S hS0 hclosed u _
  by_cases hu : u = v0
  · exact hu ▸ hS0
  · exact (hclosed v0 u (hpos v0 u (fun e => hu e.symm))).1 hS0

/-! ### Converting an Eulerian circuit + keeping allocation into an explicit permutation -/

/-- Emit a residue sequence from a walk `(v, w)` by inserting `remK u` keeping (`0`) steps the
    first time each vertex `u` is visited. -/
def emitWalk {q : Nat} (remK : Fin q → Nat) : Fin q → List (Fin q) → List Nat
  | v, [] => repList (remK v) [0]
  | v, u :: rest =>
      repList (remK v) [0] ++ ((finSub u v).val :: emitWalk (fun j => if j = v then 0 else remK j) u rest)

theorem emitWalk_lt {q : Nat} (hq : 0 < q) (remK : Fin q → Nat) (v : Fin q) (w : List (Fin q)) :
    ∀ r ∈ emitWalk remK v w, r < q := by
  induction w generalizing v remK with
  | nil =>
    intro r hr
    simp only [emitWalk] at hr
    have h0 : ∀ k x, x ∈ repList k [0] → x = 0 := by
      intro k x
      induction k with
      | zero => intro h; cases h
      | succ k ih =>
        intro h; simp only [repList, List.cons_append, List.nil_append, List.mem_cons] at h
        cases h with
        | inl h1 => exact h1
        | inr h2 => exact ih h2
    rw [h0 _ _ hr]; exact hq
  | cons u rest ih =>
    intro r hr
    simp only [emitWalk, List.mem_append, List.mem_cons] at hr
    rcases hr with hrep | rfl | htail
    · have h0 : ∀ k x, x ∈ repList k [0] → x = 0 := by
        intro k x
        induction k with
        | zero => intro h; cases h
        | succ k ih' =>
          intro h; simp only [repList, List.cons_append, List.nil_append, List.mem_cons] at h
          cases h with
          | inl h1 => exact h1
          | inr h2 => exact ih' h2
      rw [h0 _ _ hrep]; exact hq
    · exact (finSub u v).isLt
    · exact ih _ u r htail

theorem resCount_repList_zero (q r k : Nat) :
    resCount q r (repList k [0]) = if r = 0 then k else 0 := by
  rw [resCount_repList]
  simp only [resCount, Nat.zero_mod, Nat.add_zero]
  by_cases hr : r = 0
  · rw [hr]; simp
  · have hne : ¬ (0 = r) := fun e => hr e.symm
    simp [hr, hne]

theorem emitWalk_resCount_zero {q : Nat} (remK : Fin q → Nat)
    (v : Fin q) (w : List (Fin q))
    (hno : ∀ i, walkEdgeCount v w i i = 0)
    (hcov : ∀ j, 0 < remK j → (j = v ∨ j ∈ w)) :
    resCount q 0 (emitWalk remK v w) = sumFin remK := by
  induction w generalizing v remK with
  | nil =>
    simp only [emitWalk, resCount_repList_zero q 0, ite_true]
    have heq : ∀ j, remK j = if j = v then remK v else 0 := by
      intro j
      by_cases hj : j = v
      · rw [hj]; simp
      · simp only [hj, ite_false]
        apply Classical.byContradiction
        intro hnz
        cases hcov j (by omega) with
        | inl h1 => exact hj h1
        | inr h2 => cases h2
    rw [sumFin_eq _ _ heq, sumFin_ite_eq v (remK v)]
  | cons u rest ih =>
    simp only [emitWalk, resCount_append, resCount_repList_zero q 0, ite_true]
    have huv : u ≠ v := by
      intro heq; rw [heq] at hno
      have hv := hno v
      simp [walkEdgeCount] at hv
    have hno' : ∀ i, walkEdgeCount u rest i i = 0 := by
      intro i
      have hi := hno i
      simp only [walkEdgeCount] at hi
      omega
    have hcov' : ∀ j, 0 < (if j = v then 0 else remK j) → (j = u ∨ j ∈ rest) := by
      intro j hj
      by_cases hjv : j = v
      · simp [hjv] at hj
      · simp only [hjv, ite_false] at hj
        cases hcov j hj with
        | inl h1 => exact absurd h1 hjv
        | inr h2 =>
          cases h2 with
          | head => exact Or.inl rfl
          | tail _ h3 => exact Or.inr h3
    have hsum : remK v + sumFin (fun j => if j = v then 0 else remK j) = sumFin remK := by
      have h1 : sumFin (fun j => (if j = v then remK v else 0) + (if j = v then 0 else remK j)) =
          sumFin remK := by
        apply sumFin_eq; intro j; by_cases hj : j = v <;> simp [hj]
      rw [sumFin_add, sumFin_ite_eq v (remK v)] at h1
      exact h1
    have hne : (finSub u v).val ≠ 0 := fun h0 => huv ((finSub_eq_zero_iff u v).1 h0)
    have hmod : (finSub u v).val % q = (finSub u v).val := Nat.mod_eq_of_lt (finSub u v).isLt
    simp only [resCount, hmod, hne, ite_false, Nat.zero_add]
    rw [ih _ u hno' hcov', hsum]

theorem emitWalk_resCount_nonzero {q : Nat} (remK : Fin q → Nat)
    (v : Fin q) (w : List (Fin q)) (r : Fin q) (hr : r.val ≠ 0) :
    resCount q r.val (emitWalk remK v w) = sumFin (fun i => walkEdgeCount v w i (finAdd i r)) := by
  induction w generalizing v remK with
  | nil =>
    simp only [emitWalk, resCount_repList_zero q r.val, hr, ite_false, walkEdgeCount, sumFin_zero]
  | cons u rest ih =>
    simp only [emitWalk, resCount_append, resCount_repList_zero q r.val, hr, ite_false,
               Nat.zero_add, resCount, walkEdgeCount, sumFin_add]
    rw [ih _ u]
    congr 1
    have hmod : (finSub u v).val % q = (finSub u v).val := Nat.mod_eq_of_lt (finSub u v).isLt
    rw [hmod]
    have hiff : ∀ i : Fin q, (i = v ∧ finAdd i r = u) ↔ (i = v ∧ (finSub u v).val = r.val) := by
      intro i
      constructor
      · rintro ⟨hi, heq⟩
        refine ⟨hi, ?_⟩
        rw [hi] at heq
        rw [← heq, finSub_finAdd_left]
      · rintro ⟨hi, hval⟩
        refine ⟨hi, ?_⟩
        have hfin : r = finSub u v := Fin.ext hval.symm
        rw [hi, hfin, finAdd_finSub_right]
    have hfun : (fun i => if i = v ∧ finAdd i r = u then 1 else 0) =
        (fun i => if i = v ∧ (finSub u v).val = r.val then 1 else 0) := by
      funext i
      by_cases h : i = v ∧ (finSub u v).val = r.val
      · have h' := (hiff i).2 h; rw [h.1] at h'; simp [h.1, h.2, h'.2]
      · have hn : ¬ (i = v ∧ finAdd i r = u) := fun hc => h ((hiff i).1 hc)
        simp only [h, hn, ite_false]
    rw [hfun]
    by_cases heq : (finSub u v).val = r.val
    · simp only [heq, and_true, ite_true]
      exact (sumFin_ite_eq v 1).symm
    · simp [heq, sumFin_zero]

theorem cols_repList_zero_cons (q p : Nat) (hp : p < q) (k s : Nat)
    (tail : List Nat) (c : Nat) :
    cnt c (cols q p (repList k [0] ++ (s :: tail))) =
    (if p = c then 1 + k else 0) + cnt c (cols q ((p + s) % q) tail) := by
  induction k with
  | zero =>
    simp only [repList, List.nil_append, cols, cnt, Nat.add_zero, Nat.mod_eq_of_lt hp]
    rw [cols_start_mod q (p + s) tail]
  | succ k ih =>
    simp only [repList, List.cons_append, List.nil_append, cols, cnt, Nat.add_zero,
               Nat.mod_eq_of_lt hp]
    rw [ih]
    by_cases hpc : p = c <;> simp [hpc] <;> omega

theorem cols_repList_zero (q p : Nat) (hp : p < q) (k c : Nat) :
    cnt c (cols q p (repList k [0])) = if p = c then 1 + k else 0 := by
  induction k with
  | zero => simp [repList, cols, cnt, Nat.mod_eq_of_lt hp]
  | succ k ih =>
    simp only [repList, List.cons_append, List.nil_append, cols, cnt, Nat.add_zero,
               Nat.mod_eq_of_lt hp, ih]
    by_cases hpc : p = c <;> simp [hpc] <;> omega

theorem emitWalk_cols {q : Nat} (remK : Fin q → Nat)
    (v : Fin q) (w : List (Fin q))
    (hcov : ∀ j, 0 < remK j → (j = v ∨ j ∈ w)) (j : Fin q) :
    cnt j.val (cols q v.val (emitWalk remK v w)) =
    (if j = v then 1 else 0) + remK j + sumFin (fun i => walkEdgeCount v w i j) := by
  induction w generalizing v remK with
  | nil =>
    simp only [emitWalk, cols_repList_zero q v.val v.isLt, walkEdgeCount, sumFin_zero, Nat.add_zero]
    by_cases hj : j = v
    · rw [hj]; simp
    · have hne : v.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      have h0 : remK j = 0 := by
        apply Classical.byContradiction
        intro hnz
        cases hcov j (by omega) with
        | inl h1 => exact hj h1
        | inr h2 => cases h2
      simp [hj, hne, h0]
  | cons u rest ih =>
    simp only [emitWalk, cols_repList_zero_cons q v.val v.isLt]
    have hstep : (v.val + (finSub u v).val) % q = u.val := by
      have hadd := finAdd_finSub_right v u
      have := congrArg Fin.val hadd
      simpa [finAdd] using this
    rw [hstep]
    have hcov' : ∀ x, 0 < (if x = v then 0 else remK x) → (x = u ∨ x ∈ rest) := by
      intro x hx
      by_cases hxv : x = v
      · simp [hxv] at hx
      · simp only [hxv, ite_false] at hx
        cases hcov x hx with
        | inl h1 => exact absurd h1 hxv
        | inr h2 =>
          cases h2 with
          | head => exact Or.inl rfl
          | tail _ h3 => exact Or.inr h3
    rw [ih _ u hcov']
    simp only [walkEdgeCount, sumFin_add]
    have h1 : sumFin (fun i => if i = v ∧ j = u then 1 else 0) = if j = u then 1 else 0 := by
      by_cases hju : j = u
      · rw [hju]
        have heq : (fun i => if i = v ∧ u = u then 1 else 0) =
            (fun i => if i = v then 1 else 0) := by funext i; simp
        rw [heq, sumFin_ite_eq v 1]; simp
      · simp [hju, sumFin_zero]
    rw [h1]
    by_cases hjv : j = v
    · rw [hjv]; simp
    · have hne : v.val ≠ j.val := fun e => hjv (Fin.ext e.symm)
      simp [hjv, hne]; omega

/-- **Exact realization of strictly positive admissible flows:**
    every `AdmissibleFlow q D F K p` (`q ≥ 2`) with `∀ i ≠ j, 0 < F i j` is realized by an
    explicit permutation `vs.Perm (List.range' 1 (q * D))` with exact colour counts
    `cnt j.val (cols q 0 vs) = (if j.val = 0 then 1 else 0) + p j`. -/
theorem realize_admissible_pos (q D : Nat) (hq : 2 ≤ q)
    (F : Fin q → Fin q → Nat) (K p : Fin q → Nat)
    (hf : AdmissibleFlow q D F K p)
    (hpos : ∀ i j, i ≠ j → 0 < F i j) :
    ∃ vs : List Nat, vs.Perm (List.range' 1 (q * D)) ∧
      ∀ j : Fin q, cnt j.val (cols q 0 vs) = (if j.val = 0 then 1 else 0) + p j := by
  have hq0 : 0 < q := by omega
  let v0 : Fin q := ⟨0, hq0⟩
  obtain ⟨w, hlast, hedges⟩ := hierholzer_pos F v0 hf.balance hpos
  have hno : ∀ i, walkEdgeCount v0 w i i = 0 := fun i => by rw [hedges i i]; exact hf.diag_zero i
  have hcov : ∀ j, 0 < K j → (j = v0 ∨ j ∈ w) := by
    intro j _
    by_cases hj : j = v0
    · exact Or.inl hj
    · have hpos_e : 0 < walkEdgeCount v0 w v0 j := by
        rw [hedges v0 j]; exact hpos v0 j (fun e => hj e.symm)
      exact (walkEdgeCount_mem v0 w v0 j hpos_e).2
  let rs := emitWalk K v0 w
  have hlt : ∀ r ∈ rs, r < q := emitWalk_lt hq0 K v0 w
  have hcnt : ∀ r < q, resCount q r rs = rangeResCount q r (q * D) := by
    intro r hr
    rw [rangeResCount_mul q D r hq0 hr]
    by_cases hr0 : r = 0
    · subst hr0
      rw [emitWalk_resCount_zero K v0 w hno hcov, hf.keep_budget]
    · have hfin : (⟨r, hr⟩ : Fin q).val ≠ 0 := hr0
      have hres := emitWalk_resCount_nonzero K v0 w ⟨r, hr⟩ hfin
      simp only [] at hres
      rw [hres]
      rw [sumFin_eq _ (fun i => F i (finAdd i ⟨r, hr⟩)) (fun i => hedges i _)]
      exact hf.step_budget ⟨r, hr⟩ hfin
  obtain ⟨hperm, hcols⟩ := realize_residue_seq q (q * D) hq0 rs hlt hcnt
  refine ⟨assignValues q (fun _ => 0) rs, hperm, fun j => ?_⟩
  rw [hcols 0]
  have hcol := emitWalk_cols K v0 w hcov j
  have hv0 : v0.val = 0 := rfl
  rw [hv0] at hcol
  rw [hcol, hf.coord_eq j]
  have hsum : sumFin (fun i => walkEdgeCount v0 w i j) = sumFin (fun i => F i j) :=
    sumFin_eq _ _ (fun i => hedges i j)
  rw [hsum]
  have hiff : (j = v0) ↔ (j.val = 0) :=
    ⟨fun e => e ▸ rfl, fun hv => Fin.ext hv⟩
  by_cases hj0 : j.val = 0
  · have hjv : j = v0 := hiff.2 hj0
    rw [hjv]; simp [hv0]; omega
  · have hne : j ≠ v0 := fun e => hj0 (hiff.1 e)
    simp only [hj0, hne, ite_false]; omega

/-- **Quantitative completeness `Q_q ⊆ P_q` (Theorem 1 / Section 3 of `colour_splits.tex`):**
    for EVERY `q ≥ 2`, EVERY `AdmissibleFlow q D F K p` (even disconnected or on the boundary of `Q_q`),
    and EVERY resolution parameter `m ≥ 1`, adding a single uniform complete-graph perturbation
    yields an explicit permutation `vs.Perm (List.range' 1 (q * (m * D + q)))` with
    `cnt j.val (cols q 0 vs) = (if j.val = 0 then 1 else 0) + m * p j + q`.
    In particular `|cnt j / n - p j / (q * D)| ≤ O(q / (m * D)) → 0` as `m → ∞`. -/
theorem realize_admissible_approx (q D m : Nat) (hq : 2 ≤ q)
    (F : Fin q → Fin q → Nat) (K p : Fin q → Nat)
    (hf : AdmissibleFlow q D F K p) :
    ∃ vs : List Nat, vs.Perm (List.range' 1 (q * (m * D + q))) ∧
      ∀ j : Fin q, cnt j.val (cols q 0 vs) = (if j.val = 0 then 1 else 0) + (m * p j + q) := by
  let Fm : Fin q → Fin q → Nat := fun i j => if i = j then 0 else m * F i j + 1
  let Km : Fin q → Nat := fun j => m * K j + 1
  let pm : Fin q → Nat := fun j => m * p j + q
  have hFm_diag : ∀ i, Fm i i = 0 := fun i => by simp [Fm]
  have hFm_in : ∀ j : Fin q, sumFin (fun i => Fm i j) = m * sumFin (fun i => F i j) + (q - 1) := by
    intro j
    have hsplit : ∀ i : Fin q, Fm i j = m * F i j + (if i = j then 0 else 1) := by
      intro i
      by_cases hij : i = j
      · rw [hij]; simp [Fm, hf.diag_zero j]
      · simp [Fm, hij]
    rw [sumFin_eq _ _ hsplit, sumFin_add, sumFin_mul_left]
    have h1 : sumFin (fun i : Fin q => (if i = j then 0 else 1) + (if i = j then 1 else 0)) =
        sumFin (fun _ : Fin q => 1) := by
      apply sumFin_eq; intro i; by_cases hij : i = j <;> simp [hij]
    rw [sumFin_add, sumFin_ite_eq j 1, sumFin_const, Nat.mul_one] at h1
    omega
  have hFm_out : ∀ i : Fin q, sumFin (fun j => Fm i j) = m * sumFin (fun j => F i j) + (q - 1) := by
    intro i
    have hsplit : ∀ j : Fin q, Fm i j = m * F i j + (if j = i then 0 else 1) := by
      intro j
      by_cases hji : j = i
      · rw [hji]; simp [Fm, hf.diag_zero i]
      · have hij : i ≠ j := fun e => hji e.symm
        simp [Fm, hij, hji]
    rw [sumFin_eq _ _ hsplit, sumFin_add, sumFin_mul_left]
    have h1 : sumFin (fun j : Fin q => (if j = i then 0 else 1) + (if j = i then 1 else 0)) =
        sumFin (fun _ : Fin q => 1) := by
      apply sumFin_eq; intro j; by_cases hji : j = i <;> simp [hji]
    rw [sumFin_add, sumFin_ite_eq i 1, sumFin_const, Nat.mul_one] at h1
    have hcongr : m * sumFin (F i) = m * sumFin (fun j => F i j) := rfl
    omega
  have hflow : AdmissibleFlow q (m * D + q) Fm Km pm := by
    refine ⟨hFm_diag, ?_, ?_, ?_, ?_⟩
    · intro i; rw [hFm_in i, hFm_out i, hf.balance i]
    · intro r hr
      have hne : ∀ i : Fin q, i ≠ finAdd i r := by
        intro i heq
        exact hr ((finAdd_eq_self_iff i r).1 heq.symm)
      have heq : ∀ i : Fin q, Fm i (finAdd i r) = m * F i (finAdd i r) + 1 := by
        intro i; simp [Fm, hne i]
      rw [sumFin_eq _ _ heq, sumFin_add, sumFin_mul_left, sumFin_const, Nat.mul_one,
          hf.step_budget r hr]
    · simp only [Km, sumFin_add, sumFin_mul_left, sumFin_const, Nat.mul_one, hf.keep_budget]
    · intro j
      simp only [pm, Km, hFm_in j, hf.coord_eq j, Nat.mul_add]
      omega
  have hpos : ∀ i j, i ≠ j → 0 < Fm i j := by
    intro i j hij; simp only [Fm, hij, ite_false]; omega
  exact realize_admissible_pos q (m * D + q) hq Fm Km pm hflow hpos

/-! ## Section 4: Universal Potential Duality and Explicit Facet Families of `Q_q` -/

/-- **Universal Potential Duality Theorem on `Q_q`:**
    for ANY admissible flow `AdmissibleFlow q D F K p`, ANY linear objective `w : Fin q → Int`,
    ANY dual vertex potential `φ : Fin q → Int`, and ANY step-cap vector `c : Fin q → Int` satisfying
    - `w j ≤ c 0` for all `j`, and
    - `w (i + r) + φ i - φ (i + r) ≤ c r` for all `i` and `r ≠ 0`,
    we have `∑_j w j * p j ≤ D * ∑_r c r`. -/
theorem potential_duality_bound {q D : Nat} (hq : 0 < q)
    {F : Fin q → Fin q → Nat} {K p : Fin q → Nat}
    (hf : AdmissibleFlow q D F K p)
    (w φ c : Fin q → Int)
    (h0 : ∀ j : Fin q, w j ≤ c ⟨0, hq⟩)
    (hr : ∀ (i r : Fin q), r.val ≠ 0 → w (finAdd i r) + φ i - φ (finAdd i r) ≤ c r) :
    sumFinInt (fun j => w j * (p j : Int)) ≤ (D : Int) * sumFinInt c := by
  have hpot_zero : sumFinInt (fun i => sumFinInt (fun j => (φ i - φ j) * (F i j : Int))) = 0 := by
    have hsplit : ∀ i : Fin q,
        sumFinInt (fun j => (φ i - φ j) * (F i j : Int)) =
        φ i * (sumFin (fun j => F i j) : Int) - sumFinInt (fun j => φ j * (F i j : Int)) := by
      intro i
      have h1 : ∀ j, (φ i - φ j) * (F i j : Int) = φ i * (F i j : Int) - φ j * (F i j : Int) :=
        fun j => Int.sub_mul _ _ _
      rw [sumFinInt_eq _ _ h1, sumFinInt_sub, sumFinInt_mul_left, sumFinInt_ofNat]
    rw [sumFinInt_eq _ _ hsplit, sumFinInt_sub, sumFinInt_swap]
    have h2 : ∀ j : Fin q, sumFinInt (fun i => φ j * (F i j : Int)) =
        φ j * (sumFin (fun i => F i j) : Int) := by
      intro j; rw [sumFinInt_mul_left, sumFinInt_ofNat]
    rw [sumFinInt_eq _ _ h2]
    have h3 : ∀ i : Fin q, φ i * (sumFin (fun j => F i j) : Int) =
        φ i * (sumFin (fun j => F j i) : Int) := by
      intro i; rw [hf.balance i]
    rw [sumFinInt_eq _ _ h3]
    omega
  have hp_expand : sumFinInt (fun j => w j * (p j : Int)) =
      sumFinInt (fun j => w j * (K j : Int)) +
      sumFinInt (fun i => sumFinInt (fun j => w j * (F i j : Int))) := by
    have h1 : ∀ j : Fin q, w j * (p j : Int) =
        w j * (K j : Int) + sumFinInt (fun i => w j * (F i j : Int)) := by
      intro j
      rw [hf.coord_eq j, Int.natCast_add, Int.mul_add, sumFinInt_mul_left, sumFinInt_ofNat]
    rw [sumFinInt_eq _ _ h1, sumFinInt_add, sumFinInt_swap]
  have hK_le : sumFinInt (fun j => w j * (K j : Int)) ≤ (D : Int) * c ⟨0, hq⟩ := by
    have h1 : sumFinInt (fun j => w j * (K j : Int)) ≤
        sumFinInt (fun j => c ⟨0, hq⟩ * (K j : Int)) := by
      apply sumFinInt_le
      intro j
      exact Int.mul_le_mul_of_nonneg_right (h0 j) (Int.natCast_nonneg _)
    rw [sumFinInt_mul_left, sumFinInt_ofNat, hf.keep_budget, Int.mul_comm] at h1
    exact h1
  have hF_eq : sumFinInt (fun i => sumFinInt (fun j => w j * (F i j : Int))) =
      sumFinInt (fun r => sumFinInt (fun i =>
        (w (finAdd i r) + φ i - φ (finAdd i r)) * (F i (finAdd i r) : Int))) := by
    have hadd0 : sumFinInt (fun i => sumFinInt (fun j => w j * (F i j : Int))) =
        sumFinInt (fun i => sumFinInt (fun j => (w j + φ i - φ j) * (F i j : Int))) := by
      have hsum : sumFinInt (fun i => sumFinInt (fun j => (w j + φ i - φ j) * (F i j : Int))) =
          sumFinInt (fun i => sumFinInt (fun j => w j * (F i j : Int))) +
          sumFinInt (fun i => sumFinInt (fun j => (φ i - φ j) * (F i j : Int))) := by
        rw [← sumFinInt_add]
        apply sumFinInt_eq; intro i
        rw [← sumFinInt_add]
        apply sumFinInt_eq; intro j
        have hlin : w j + φ i - φ j = w j + (φ i - φ j) := by omega
        rw [hlin, Int.add_mul]
      rw [hsum, hpot_zero, Int.add_zero]
    rw [hadd0]
    have hbij : ∀ i : Fin q,
        sumFinInt (fun j => (w j + φ i - φ j) * (F i j : Int)) =
        sumFinInt (fun r => (w (finAdd i r) + φ i - φ (finAdd i r)) * (F i (finAdd i r) : Int)) := by
      intro i
      exact (sumFinInt_bij (fun r => finAdd i r) (fun j => finSub j i)
        (fun r => finSub_finAdd_left i r) (fun j => finAdd_finSub_right i j)
        (fun j => (w j + φ i - φ j) * (F i j : Int))).symm
    rw [sumFinInt_eq _ _ hbij, sumFinInt_swap]
  have hF_le : sumFinInt (fun i => sumFinInt (fun j => w j * (F i j : Int))) ≤
      sumFinInt (fun r => if r = ⟨0, hq⟩ then (0 : Int) else (D : Int) * c r) := by
    rw [hF_eq]
    apply sumFinInt_le
    intro r
    by_cases hr0 : r = ⟨0, hq⟩
    · rw [hr0]
      simp only [ite_true]
      have hzero : sumFinInt (fun i => (w (finAdd i ⟨0, hq⟩) + φ i - φ (finAdd i ⟨0, hq⟩)) *
          (F i (finAdd i ⟨0, hq⟩) : Int)) = 0 := by
        rw [sumFinInt_eq _ (fun _ => 0)]
        · exact sumListInt_zero _
        · intro i; rw [finAdd_zero hq i, hf.diag_zero i]; simp
      omega
    · simp only [hr0, ite_false]
      have hne : r.val ≠ 0 := fun hv => hr0 (Fin.ext hv)
      have hle : sumFinInt (fun i => (w (finAdd i r) + φ i - φ (finAdd i r)) * (F i (finAdd i r) : Int)) ≤
          sumFinInt (fun i => c r * (F i (finAdd i r) : Int)) := by
        apply sumFinInt_le; intro i
        exact Int.mul_le_mul_of_nonneg_right (hr i r hne) (Int.natCast_nonneg _)
      rw [sumFinInt_mul_left, sumFinInt_ofNat, hf.step_budget r hne, Int.mul_comm] at hle
      exact hle
  have htotal_c : (D : Int) * c ⟨0, hq⟩ +
      sumFinInt (fun r => if r = ⟨0, hq⟩ then (0 : Int) else (D : Int) * c r) =
      (D : Int) * sumFinInt c := by
    have hsplit : sumFinInt (fun r : Fin q =>
        (if r = ⟨0, hq⟩ then (D : Int) * c ⟨0, hq⟩ else 0) +
        (if r = ⟨0, hq⟩ then (0 : Int) else (D : Int) * c r)) =
        sumFinInt (fun r => (D : Int) * c r) := by
      apply sumFinInt_eq; intro r
      by_cases hr0 : r = ⟨0, hq⟩
      · rw [hr0]; simp
      · simp [hr0]
    rw [sumFinInt_add, sumFinInt_mul_left] at hsplit
    have hite : sumFinInt (fun r : Fin q => if r = ⟨0, hq⟩ then (D : Int) * c ⟨0, hq⟩ else 0) =
        (D : Int) * c ⟨0, hq⟩ := by
      have hlist : ∀ (l : List (Fin q)), l.Nodup → ⟨0, hq⟩ ∈ l →
          sumListInt l (fun r => if r = ⟨0, hq⟩ then (D : Int) * c ⟨0, hq⟩ else 0) =
          (D : Int) * c ⟨0, hq⟩ := by
        intro l hnd hmem
        induction l with
        | nil => cases hmem
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          simp only [sumListInt_cons]
          by_cases hx : x = ⟨0, hq⟩
          · rw [hx] at hnd ⊢
            have h0s : sumListInt xs (fun r => if r = ⟨0, hq⟩ then (D : Int) * c ⟨0, hq⟩ else 0) = 0 := by
              rw [sumListInt_eq xs _ (fun _ => 0)]
              · exact sumListInt_zero xs
              · intro y hy; have hne : y ≠ ⟨0, hq⟩ := fun e => hnd.1 (e ▸ hy); simp [hne]
            rw [h0s]; simp
          · have hmem' : ⟨0, hq⟩ ∈ xs := by
              cases hmem with
              | head => exact absurd rfl hx
              | tail _ h => exact h
            simp [hx, ih hnd.2 hmem']
      exact hlist (List.finRange q) (List.nodup_finRange q) (List.mem_finRange _)
    rw [hite] at hsplit
    exact hsplit
  omega

/-! ### Facet Family 1: Universal Difference-Set Facets (`2 ∑_{j ∈ S} p_j ≤ (q + |S - S|) D`) -/

/-- Decidable membership of `r ∈ S - S` for a subset `S : Fin q → Bool`. -/
def inDiffSet {q : Nat} (S : Fin q → Bool) (r : Fin q) : Bool :=
  (List.finRange q).any (fun i => S i && S (finAdd i r))

theorem inDiffSet_true_iff {q : Nat} (S : Fin q → Bool) (r : Fin q) :
    inDiffSet S r = true ↔ ∃ i : Fin q, S i = true ∧ S (finAdd i r) = true := by
  unfold inDiffSet
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩
    rw [Bool.and_eq_true] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, List.mem_finRange i, ?_⟩
    rw [Bool.and_eq_true]; exact hi

/-- Cardinality `|S - S|` of the difference set `S - S ⊆ ℤ/qℤ`. -/
def diffSetSize {q : Nat} (S : Fin q → Bool) : Nat :=
  sumFin (fun r => if inDiffSet S r then 1 else 0)

/-- **Universal Difference-Set Facet Family on `Q_q`:**
    for EVERY `q ≥ 1`, EVERY `AdmissibleFlow q D F K p`, and EVERY subset `S : Fin q → Bool`,
    `2 * ∑_{j ∈ S} p j ≤ (q + |S - S|) * D`. -/
theorem diff_set_facet {q D : Nat} (hq : 0 < q)
    {F : Fin q → Fin q → Nat} {K p : Fin q → Nat}
    (hf : AdmissibleFlow q D F K p) (S : Fin q → Bool) :
    2 * sumFin (fun j => if S j then p j else 0) ≤ (q + diffSetSize S) * D := by
  let w : Fin q → Int := fun j => if S j then 2 else 0
  let φ : Fin q → Int := fun j => if S j then 1 else 0
  let c : Fin q → Int := fun r => 1 + if inDiffSet S r then 1 else 0
  have h0 : ∀ j : Fin q, w j ≤ c ⟨0, hq⟩ := by
    intro j
    simp only [w, c]
    by_cases hSj : S j = true
    · have h0in : inDiffSet S ⟨0, hq⟩ = true :=
        (inDiffSet_true_iff S ⟨0, hq⟩).2 ⟨j, hSj, by rw [finAdd_zero hq j]; exact hSj⟩
      simp [hSj, h0in]
    · simp only [Bool.not_eq_true] at hSj
      cases inDiffSet S ⟨0, hq⟩ <;> simp [hSj]
  have hr : ∀ (i r : Fin q), r.val ≠ 0 → w (finAdd i r) + φ i - φ (finAdd i r) ≤ c r := by
    intro i r _
    simp only [w, φ, c]
    by_cases h1 : S i = true <;> by_cases h2 : S (finAdd i r) = true
    · have hin : inDiffSet S r = true := (inDiffSet_true_iff S r).2 ⟨i, h1, h2⟩
      simp [h1, h2, hin]
    · simp only [Bool.not_eq_true] at h2; cases inDiffSet S r <;> simp [h1, h2]
    · simp only [Bool.not_eq_true] at h1; cases inDiffSet S r <;> simp [h1, h2]
    · simp only [Bool.not_eq_true] at h1 h2; cases inDiffSet S r <;> simp [h1, h2]
  have hdual := potential_duality_bound hq hf w φ c h0 hr
  have hL : sumFinInt (fun j => w j * (p j : Int)) =
      ((2 * sumFin (fun j => if S j then p j else 0) : Nat) : Int) := by
    have h1 : ∀ j : Fin q, w j * (p j : Int) =
        ((2 * if S j then p j else 0 : Nat) : Int) := by
      intro j; simp only [w]; cases S j <;> simp
    rw [sumFinInt_eq _ _ h1, sumFinInt_ofNat, sumFin_mul_left]
  have hR : sumFinInt c = ((q + diffSetSize S : Nat) : Int) := by
    have h1 : ∀ r : Fin q, c r = ((1 + if inDiffSet S r then 1 else 0 : Nat) : Int) := by
      intro r; simp only [c]; cases inDiffSet S r <;> simp
    rw [sumFinInt_eq _ _ h1, sumFinInt_ofNat, sumFin_add, sumFin_const, Nat.mul_one]
    rfl
  rw [hL, hR] at hdual
  have hnat : ((2 * sumFin (fun j => if S j then p j else 0) : Nat) : Int) ≤
      (((q + diffSetSize S) * D : Nat) : Int) := by
    rw [Int.natCast_mul (q + diffSetSize S) D, Int.mul_comm ((q + diffSetSize S : Nat) : Int) (D : Int)]
    exact hdual
  exact Int.ofNat_le.1 hnat

/-- Specialization 1: Single-coordinate upper bound `2 * p a ≤ (q + 1) * D` (`p_a ≤ (q+1)/(2q)`). -/
theorem single_coord_bound {q D : Nat} (hq : 0 < q)
    {F : Fin q → Fin q → Nat} {K p : Fin q → Nat}
    (hf : AdmissibleFlow q D F K p) (a : Fin q) :
    2 * p a ≤ (q + 1) * D := by
  let S : Fin q → Bool := fun j => decide (j = a)
  have hfacet := diff_set_facet hq hf S
  have hsum : sumFin (fun j => if S j then p j else 0) = p a := by
    have heq : (fun j => if S j then p j else 0) = (fun j => if j = a then p a else 0) := by
      funext j; simp only [S]; by_cases hj : j = a
      · rw [hj]; simp
      · simp [hj]
    rw [heq, sumFin_ite_eq a (p a)]
  have hdiff : diffSetSize S ≤ 1 := by
    unfold diffSetSize
    have hle : sumFin (fun r => if inDiffSet S r then 1 else 0) ≤
        sumFin (fun r => if r = ⟨0, hq⟩ then 1 else 0) := by
      apply sumFin_le; intro r
      by_cases hin : inDiffSet S r = true
      · obtain ⟨i, hi1, hi2⟩ := (inDiffSet_true_iff S r).1 hin
        simp only [S, decide_eq_true_eq] at hi1 hi2
        rw [hi1] at hi2
        have hr0 : r.val = 0 := (finAdd_eq_self_iff a r).1 hi2
        have hreq : r = ⟨0, hq⟩ := Fin.ext hr0
        rw [hin, hreq]; simp
      · simp only [Bool.not_eq_true] at hin; simp [hin]
    rw [sumFin_ite_eq ⟨0, hq⟩ 1] at hle
    exact hle
  rw [hsum] at hfacet
  have hmul : (q + diffSetSize S) * D ≤ (q + 1) * D := Nat.mul_le_mul_right D (by omega)
  omega

/-- Specialization 2: Universal pair facet `2 * (p a + p b) ≤ (q + 3) * D` (`a ≠ b`). -/
theorem pair_facet {q D : Nat} (hq : 0 < q)
    {F : Fin q → Fin q → Nat} {K p : Fin q → Nat}
    (hf : AdmissibleFlow q D F K p) (a b : Fin q) (hab : a ≠ b) :
    2 * (p a + p b) ≤ (q + 3) * D := by
  let S : Fin q → Bool := fun j => decide (j = a ∨ j = b)
  have hfacet := diff_set_facet hq hf S
  have hsum : sumFin (fun j => if S j then p j else 0) = p a + p b := by
    have heq : (fun j => if S j then p j else 0) =
        (fun j => (if j = a then p a else 0) + (if j = b then p b else 0)) := by
      funext j; simp only [S]
      by_cases hja : j = a
      · rw [hja]; simp [hab]
      · by_cases hjb : j = b
        · rw [hjb]; simp [hab.symm]
        · simp [hja, hjb]
    rw [heq, sumFin_add, sumFin_ite_eq a (p a), sumFin_ite_eq b (p b)]
  have hdiff : diffSetSize S ≤ 3 := by
    unfold diffSetSize
    let r0 : Fin q := ⟨0, hq⟩
    let r1 : Fin q := finSub b a
    let r2 : Fin q := finSub a b
    have hle : sumFin (fun r => if inDiffSet S r then 1 else 0) ≤
        sumFin (fun r => (if r = r0 then 1 else 0) +
          ((if r = r1 then 1 else 0) + (if r = r2 then 1 else 0))) := by
      apply sumFin_le; intro r
      by_cases hin : inDiffSet S r = true
      · obtain ⟨i, hi1, hi2⟩ := (inDiffSet_true_iff S r).1 hin
        simp only [S, decide_eq_true_eq] at hi1 hi2
        rcases hi1 with rfl | rfl <;> rcases hi2 with h2 | h2
        · have heq : r = r0 := Fin.ext ((finAdd_eq_self_iff i r).1 h2)
          rw [hin, heq]; simp
        · have heq : r = r1 := by dsimp [r1]; rw [← h2, finSub_finAdd_left]
          rw [hin, heq]; simp; omega
        · have heq : r = r2 := by dsimp [r2]; rw [← h2, finSub_finAdd_left]
          rw [hin, heq]; simp; omega
        · have heq : r = r0 := Fin.ext ((finAdd_eq_self_iff i r).1 h2)
          rw [hin, heq]; simp
      · simp only [Bool.not_eq_true] at hin; simp [hin]
    rw [sumFin_add, sumFin_add, sumFin_ite_eq r0 1, sumFin_ite_eq r1 1, sumFin_ite_eq r2 1] at hle
    exact hle
  rw [hsum] at hfacet
  have hmul : (q + diffSetSize S) * D ≤ (q + 3) * D := Nat.mul_le_mul_right D (by omega)
  omega

/-- Specialization 3: Antipodal pair facet for even `q = 2h`: `2 * (p a + p (a + h)) ≤ (q + 2) * D`. -/
theorem antipodal_facet {q D h : Nat} (hq : q = 2 * h) (hh : 0 < h)
    {F : Fin q → Fin q → Nat} {K p : Fin q → Nat}
    (hf : AdmissibleFlow q D F K p) (a : Fin q) :
    let step : Fin q := ⟨h, by omega⟩
    2 * (p a + p (finAdd a step)) ≤ (q + 2) * D := by
  intro step
  have hq0 : 0 < q := by omega
  let b := finAdd a step
  have hab : a ≠ b := by
    intro heq
    have h0 := (finAdd_eq_self_iff a step).1 heq.symm
    simp only [step] at h0; omega
  have hsub1 : finSub b a = step := finSub_finAdd_left a step
  have hsub2 : finSub a b = step := by
    apply Fin.ext
    have ha := a.isLt
    simp only [b, step, finSub, finAdd]
    by_cases hlt : a.val + h < q
    · rw [Nat.mod_eq_of_lt hlt]
      have heq : a.val + q - (a.val + h) = h := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
    · rw [mod_of_ge_lt (a.val + h) q (by omega) (by omega)]
      have heq : a.val + q - (a.val + h - q) = q + h := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  let S : Fin q → Bool := fun j => decide (j = a ∨ j = b)
  have hfacet := diff_set_facet hq0 hf S
  have hsum : sumFin (fun j => if S j then p j else 0) = p a + p b := by
    have heq : (fun j => if S j then p j else 0) =
        (fun j => (if j = a then p a else 0) + (if j = b then p b else 0)) := by
      funext j; simp only [S]
      by_cases hja : j = a
      · rw [hja]; simp [hab]
      · by_cases hjb : j = b
        · rw [hjb]; simp [hab.symm]
        · simp [hja, hjb]
    rw [heq, sumFin_add, sumFin_ite_eq a (p a), sumFin_ite_eq b (p b)]
  have hdiff : diffSetSize S ≤ 2 := by
    unfold diffSetSize
    let r0 : Fin q := ⟨0, hq0⟩
    have hle : sumFin (fun r => if inDiffSet S r then 1 else 0) ≤
        sumFin (fun r => (if r = r0 then 1 else 0) + (if r = step then 1 else 0)) := by
      apply sumFin_le; intro r
      by_cases hin : inDiffSet S r = true
      · obtain ⟨i, hi1, hi2⟩ := (inDiffSet_true_iff S r).1 hin
        simp only [S, decide_eq_true_eq] at hi1 hi2
        rcases hi1 with hi1 | hi1 <;> rcases hi2 with h2 | h2
        · rw [hi1] at h2
          have heq : r = r0 := Fin.ext ((finAdd_eq_self_iff a r).1 h2)
          rw [hin, heq]; simp
        · rw [hi1] at h2
          have heq : r = step := by rw [← hsub1, ← h2, finSub_finAdd_left]
          rw [hin, heq]; simp
        · rw [hi1] at h2
          have heq : r = step := by rw [← hsub2, ← h2, finSub_finAdd_left]
          rw [hin, heq]; simp
        · rw [hi1] at h2
          have heq : r = r0 := Fin.ext ((finAdd_eq_self_iff b r).1 h2)
          rw [hin, heq]; simp
      · simp only [Bool.not_eq_true] at hin; simp [hin]
    rw [sumFin_add, sumFin_ite_eq r0 1, sumFin_ite_eq step 1] at hle
    exact hle
  rw [hsum] at hfacet
  have hmul : (q + diffSetSize S) * D ≤ (q + 2) * D := Nat.mul_le_mul_right D (by omega)
  change 2 * (p a + p b) ≤ (q + 2) * D
  omega

/-- **Theorem 4 of `colour_splits.tex` (`thm_strict` — the `q = 3 → q ≥ 4` phase transition):**
    for every `q ≥ 4`, every `D > 0`, and every flow in `Q_q(D)`, no pair of colours can carry
    all the mass (in fact `2 * (p a + p b) ≤ (q + 3) * D < 2 * q * D`), so `Q_q` lies strictly
    inside the `≤ (q+1)/(2q)` box! -/
theorem thm_strict {q D : Nat} (hq : 4 ≤ q) (hD : 0 < D)
    {F : Fin q → Fin q → Nat} {K p : Fin q → Nat}
    (hf : AdmissibleFlow q D F K p) (a b : Fin q) (hab : a ≠ b) :
    p a + p b < q * D := by
  have hpair := pair_facet (by omega) hf a b hab
  have hlt : (q + 3) * D < 2 * (q * D) := by
    have : q + 3 < 2 * q := by omega
    calc (q + 3) * D < (2 * q) * D := Nat.mul_lt_mul_of_pos_right this hD
      _ = 2 * (q * D) := Nat.mul_assoc 2 q D
  omega

/-! ### Facet Family 2: Star-Rigidity Facets (`4 p_a + 2 ∑_{x ∈ S} p_{a+x} ≤ (2q + 2 + |S ∪ (-S)|) D`) -/

/-- Size `|S ∪ (-S)|` of the symmetrization of `S ⊆ ℤ/qℤ \ {0}`. -/
def symSetSize {q : Nat} (S : Fin q → Bool) : Nat :=
  sumFin (fun r => if r.val ≠ 0 ∧ (S r || S (finNeg r)) = true then 1 else 0)

/-- **Universal Star-Rigidity Facet Family on `Q_q`:**
    for EVERY `q ≥ 1`, EVERY `AdmissibleFlow q D F K p`, EVERY center `a : Fin q`, and EVERY
    subset `S : Fin q → Bool` with `S 0 = false`,
    `4 * p a + 2 * ∑_{x ∈ S} p (a + x) ≤ (2 * q + 2 + |S ∪ (-S)|) * D`. -/
theorem star_rigidity_facet {q D : Nat} (hq : 0 < q)
    {F : Fin q → Fin q → Nat} {K p : Fin q → Nat}
    (hf : AdmissibleFlow q D F K p) (a : Fin q) (S : Fin q → Bool)
    (hS0 : S ⟨0, hq⟩ = false) :
    4 * p a + 2 * sumFin (fun x => if S x then p (finAdd a x) else 0) ≤
      (2 * q + 2 + symSetSize S) * D := by
  let w : Fin q → Int := fun j => if j = a then 4 else if S (finSub j a) then 2 else 0
  let φ : Fin q → Int := fun j => if j = a then 2 else if S (finSub j a) then 1 else 0
  let c : Fin q → Int := fun r =>
    if r = ⟨0, hq⟩ then 4 else 2 + if (S r || S (finNeg r)) = true then 1 else 0
  have h0 : ∀ j : Fin q, w j ≤ c ⟨0, hq⟩ := by
    intro j; simp only [w, c, ite_true]
    by_cases hja : j = a
    · simp [hja]
    · simp only [hja, ite_false]; cases S (finSub j a) <;> simp
  have hr : ∀ (i r : Fin q), r.val ≠ 0 → w (finAdd i r) + φ i - φ (finAdd i r) ≤ c r := by
    intro i r hne
    have hr0 : r ≠ ⟨0, hq⟩ := fun e => hne (congrArg Fin.val e)
    simp only [w, φ, c, hr0, ite_false]
    by_cases hi : i = a
    · rw [hi]
      have hne_ir : finAdd a r ≠ a := fun e => hne ((finAdd_eq_self_iff a r).1 e)
      simp only [ite_true, hne_ir, ite_false, finSub_finAdd_left]
      cases S r <;> cases S (finNeg r) <;> simp
    · by_cases hir : finAdd i r = a
      · have hi_sub : finSub i a = finNeg r := by
          rw [← hir]
          apply Fin.ext
          have hv := i.isLt; have hrv := r.isLt
          simp only [finSub, finAdd, finNeg]
          by_cases hlt : i.val + r.val < q
          · rw [Nat.mod_eq_of_lt hlt]
            have heq : i.val + q - (i.val + r.val) = q - r.val := by omega
            rw [heq]
          · rw [mod_of_ge_lt (i.val + r.val) q (by omega) (by omega)]
            have heq : i.val + q - (i.val + r.val - q) = q + (q - r.val) := by omega
            rw [heq, Nat.add_mod_left]
        simp only [hir, hi, ite_true, ite_false, hi_sub]
        cases S r <;> cases S (finNeg r) <;> simp
      · simp only [hi, hir, ite_false]
        cases S (finSub (finAdd i r) a) <;> cases S (finSub i a) <;> cases (S r || S (finNeg r)) <;> simp
  have hdual := potential_duality_bound hq hf w φ c h0 hr
  have hL : sumFinInt (fun j => w j * (p j : Int)) =
      ((4 * p a + 2 * sumFin (fun x => if S x then p (finAdd a x) else 0) : Nat) : Int) := by
    have hsplit : ∀ j : Fin q, w j * (p j : Int) =
        (((if j = a then 4 * p a else 0) +
          (if S (finSub j a) then 2 * p j else 0) : Nat) : Int) := by
      intro j
      simp only [w]
      by_cases hja : j = a
      · rw [hja]
        have hsub0 : finSub a a = ⟨0, hq⟩ := Fin.ext (finSub_self a)
        simp [hsub0, hS0]
      · simp only [hja, ite_false, Nat.zero_add]
        cases S (finSub j a) <;> simp
    rw [sumFinInt_eq _ _ hsplit, sumFinInt_ofNat, sumFin_add, sumFin_ite_eq a (4 * p a)]
    have hbij : sumFin (fun j => if S (finSub j a) then 2 * p j else 0) =
        sumFin (fun x => if S x then 2 * p (finAdd a x) else 0) := by
      exact (sumFin_bij (fun x => finAdd a x) (fun j => finSub j a)
        (fun x => finSub_finAdd_left a x) (fun j => finAdd_finSub_right a j)
        (fun j => if S (finSub j a) then 2 * p j else 0)).symm.trans (by
          apply sumFin_eq; intro x; rw [finSub_finAdd_left])
    rw [hbij]
    have hmul2 : sumFin (fun x => if S x then 2 * p (finAdd a x) else 0) =
        2 * sumFin (fun x => if S x then p (finAdd a x) else 0) := by
      rw [← sumFin_mul_left]
      apply sumFin_eq; intro x; cases S x <;> simp
    rw [hmul2]
  have hR : sumFinInt c = ((2 * q + 2 + symSetSize S : Nat) : Int) := by
    have hsplit : ∀ r : Fin q, c r =
        ((2 + (if r = ⟨0, hq⟩ then 2 else 0) +
          (if r.val ≠ 0 ∧ (S r || S (finNeg r)) = true then 1 else 0) : Nat) : Int) := by
      intro r
      simp only [c]
      by_cases hr0 : r = ⟨0, hq⟩
      · rw [hr0]; simp
      · have hne : r.val ≠ 0 := fun hv => hr0 (Fin.ext hv)
        simp only [hr0, ite_false, Nat.add_zero]
        cases hsr : (S r || S (finNeg r))
        · simp [hne]
        · simp [hne]
    rw [sumFinInt_eq _ _ hsplit, sumFinInt_ofNat, sumFin_add, sumFin_add,
        sumFin_const, sumFin_ite_eq ⟨0, hq⟩ 2]
    unfold symSetSize
    congr 1; omega
  rw [hL, hR] at hdual
  have hnat : ((4 * p a + 2 * sumFin (fun x => if S x then p (finAdd a x) else 0) : Nat) : Int) ≤
      (((2 * q + 2 + symSetSize S) * D : Nat) : Int) := by
    rw [Int.natCast_mul, Int.mul_comm]; exact hdual
  exact Int.ofNat_le.1 hnat

/-- Opposite-pair star facet (`r ≠ 0`, `r ≠ -r`): `2 * p a + p (a + r) + p (a - r) ≤ (q + 2) * D`. -/
theorem opposite_pair_star_facet {q D : Nat} (hq : 0 < q)
    {F : Fin q → Fin q → Nat} {K p : Fin q → Nat}
    (hf : AdmissibleFlow q D F K p) (a r : Fin q)
    (hr0 : r.val ≠ 0) (hrne : r ≠ finNeg r) :
    2 * p a + p (finAdd a r) + p (finSub a r) ≤ (q + 2) * D := by
  let S : Fin q → Bool := fun x => decide (x = r ∨ x = finNeg r)
  have hS0 : S ⟨0, hq⟩ = false := by
    simp only [S, decide_eq_false_iff_not, not_or]
    refine ⟨fun e => hr0 (congrArg Fin.val e).symm, fun e => ?_⟩
    exact hr0 ((finNeg_val_eq_zero_iff r).1 (congrArg Fin.val e).symm)
  have hfacet := star_rigidity_facet hq hf a S hS0
  have hsum : sumFin (fun x => if S x then p (finAdd a x) else 0) =
      p (finAdd a r) + p (finSub a r) := by
    have heq : (fun x => if S x then p (finAdd a x) else 0) =
        (fun x => (if x = r then p (finAdd a r) else 0) +
          (if x = finNeg r then p (finAdd a (finNeg r)) else 0)) := by
      funext x; simp only [S]
      by_cases hxr : x = r
      · rw [hxr]; simp [hrne]
      · by_cases hxnr : x = finNeg r
        · rw [hxnr]; simp [hrne.symm]
        · simp [hxr, hxnr]
    rw [heq, sumFin_add, sumFin_ite_eq r _, sumFin_ite_eq (finNeg r) _, finAdd_neg_eq_sub]
  have hsym : symSetSize S ≤ 2 := by
    unfold symSetSize
    have hle : sumFin (fun x => if x.val ≠ 0 ∧ (S x || S (finNeg x)) = true then 1 else 0) ≤
        sumFin (fun x => (if x = r then 1 else 0) + (if x = finNeg r then 1 else 0)) := by
      apply sumFin_le; intro x
      by_cases hx : x = r ∨ x = finNeg r
      · rcases hx with rfl | rfl <;> split <;> simp
      · have hx1 : x ≠ r := fun e => hx (Or.inl e)
        have hx2 : x ≠ finNeg r := fun e => hx (Or.inr e)
        have h1 : S x = false := by simp [S, hx1, hx2]
        have h2 : S (finNeg x) = false := by
          simp only [S, decide_eq_false_iff_not, not_or]
          refine ⟨fun e => hx2 (by rw [← finNeg_finNeg x, e]),
                  fun e => hx1 (by rw [← finNeg_finNeg x, e, finNeg_finNeg])⟩
        simp [h1, h2]
    rw [sumFin_add, sumFin_ite_eq r 1, sumFin_ite_eq (finNeg r) 1] at hle
    exact hle
  rw [hsum] at hfacet
  have hmul : (2 * q + 2 + symSetSize S) * D ≤ 2 * ((q + 2) * D) := by
    calc (2 * q + 2 + symSetSize S) * D
        ≤ (2 * (q + 2)) * D := Nat.mul_le_mul_right D (by omega)
      _ = 2 * ((q + 2) * D) := Nat.mul_assoc 2 (q + 2) D
  omega

/-- Involution star facet (`r ≠ 0`, `r = -r`, i.e., `q = 2h` and `r = h`):
    `4 * p a + 2 * p (a + r) ≤ (2 * q + 3) * D`. -/
theorem involution_star_facet {q D : Nat} (hq : 0 < q)
    {F : Fin q → Fin q → Nat} {K p : Fin q → Nat}
    (hf : AdmissibleFlow q D F K p) (a r : Fin q)
    (hr0 : r.val ≠ 0) (hinv : finNeg r = r) :
    4 * p a + 2 * p (finAdd a r) ≤ (2 * q + 3) * D := by
  let S : Fin q → Bool := fun x => decide (x = r)
  have hS0 : S ⟨0, hq⟩ = false := by
    simp only [S, decide_eq_false_iff_not]
    exact fun e => hr0 (congrArg Fin.val e).symm
  have hfacet := star_rigidity_facet hq hf a S hS0
  have hsum : sumFin (fun x => if S x then p (finAdd a x) else 0) = p (finAdd a r) := by
    have heq : (fun x => if S x then p (finAdd a x) else 0) =
        (fun x => if x = r then p (finAdd a r) else 0) := by
      funext x; simp only [S]; by_cases hx : x = r
      · rw [hx]; simp
      · simp [hx]
    rw [heq, sumFin_ite_eq r _]
  have hsym : symSetSize S ≤ 1 := by
    unfold symSetSize
    have hle : sumFin (fun x => if x.val ≠ 0 ∧ (S x || S (finNeg x)) = true then 1 else 0) ≤
        sumFin (fun x => if x = r then 1 else 0) := by
      apply sumFin_le; intro x
      by_cases hx : x = r
      · rw [hx]; split <;> simp
      · have h1 : S x = false := by simp [S, hx]
        have h2 : S (finNeg x) = false := by
          simp only [S, decide_eq_false_iff_not]
          intro e; exact hx (by rw [← finNeg_finNeg x, e, hinv])
        simp [h1, h2]
    rw [sumFin_ite_eq r 1] at hle
    exact hle
  rw [hsum] at hfacet
  have hmul : (2 * q + 2 + symSetSize S) * D ≤ (2 * q + 3) * D :=
    Nat.mul_le_mul_right D (by omega)
  omega

/-- **Complete Characterization of the Maximal Face of `Q_q` (`prop_rigid_iff` — Proposition 3 of
    `colour_splits.tex`, both directions!):**
    a profile `p : Fin q → Nat` with `2 * p a = (q + 1) * D` belongs to `Q_q(D)` if and only if
    `p (a + r) + p (a - r) = D` for every nonzero `r : Fin q`. -/
theorem prop_rigid_iff {q D : Nat} (hq : 2 ≤ q) (a : Fin q) (p : Fin q → Nat)
    (hmax : 2 * p a = (q + 1) * D) :
    InQ q D p ↔ (∀ r : Fin q, r.val ≠ 0 → p (finAdd a r) + p (finSub a r) = D) := by
  have hq0 : 0 < q := by omega
  constructor
  · rintro ⟨F, K, hf⟩
    have hle : ∀ r : Fin q, r.val ≠ 0 → p (finAdd a r) + p (finSub a r) ≤ D := by
      intro r hr0
      by_cases hinv : r = finNeg r
      · have hstar := involution_star_facet hq0 hf a r hr0 hinv.symm
        have hsub_eq : finSub a r = finAdd a r := by
          rw [← finAdd_neg_eq_sub, ← hinv]
        have h2q : 2 * ((q + 1) * D) + D = (2 * q + 3) * D := by
          calc 2 * ((q + 1) * D) + D
              = (2 * (q + 1)) * D + 1 * D := by rw [← Nat.mul_assoc, Nat.one_mul]
            _ = (2 * (q + 1) + 1) * D := (Nat.add_mul _ _ _).symm
            _ = (2 * q + 3) * D := by
                  have hnum : 2 * (q + 1) + 1 = 2 * q + 3 := by omega
                  rw [hnum]
        rw [hsub_eq]; omega
      · have hstar := opposite_pair_star_facet hq0 hf a r hr0 hinv
        have hq2 : (q + 1) * D + D = (q + 2) * D := by
          calc (q + 1) * D + D = (q + 1) * D + 1 * D := by rw [Nat.one_mul]
            _ = (q + 1 + 1) * D := (Nat.add_mul _ _ _).symm
            _ = (q + 2) * D := by congr 1
        omega
    -- Summing `p (a + r) + p (a - r)` over all `r ≠ 0` gives `(q - 1) * D`, matching `∑_{r ≠ 0} D`!
    have hsum_all : sumFin (fun r : Fin q =>
        if r = ⟨0, hq0⟩ then 0 else p (finAdd a r) + p (finSub a r)) = (q - 1) * D := by
      have h1 : sumFin (fun r : Fin q => p (finAdd a r) + p (finSub a r)) = 2 * (q * D) := by
        rw [sumFin_add]
        have hA : sumFin (fun r => p (finAdd a r)) = sumFin p :=
          sumFin_bij (fun r => finAdd a r) (fun j => finSub j a)
            (fun r => finSub_finAdd_left a r) (fun j => finAdd_finSub_right a j) p
        have hB : sumFin (fun r => p (finSub a r)) = sumFin p :=
          sumFin_bij (fun r => finSub a r) (fun j => finSub a j)
            (fun r => finSub_finSub_left a r) (fun j => finSub_finSub_left a j) p
        rw [hA, hB, hf.sum_coords hq0]; omega
      have hsplit : sumFin (fun r : Fin q =>
          (if r = ⟨0, hq0⟩ then 0 else p (finAdd a r) + p (finSub a r)) +
          (if r = ⟨0, hq0⟩ then 2 * p a else 0)) =
          sumFin (fun r : Fin q => p (finAdd a r) + p (finSub a r)) := by
        apply sumFin_eq; intro r
        by_cases hr : r = ⟨0, hq0⟩
        · rw [hr]
          have hsub0 : finSub a ⟨0, hq0⟩ = a := by
            rw [← finAdd_neg_eq_sub]; apply Fin.ext; simp [finNeg, finAdd, Nat.mod_eq_of_lt a.isLt]
          rw [finAdd_zero hq0 a, hsub0]; simp; omega
        · simp [hr]
      rw [sumFin_add, sumFin_ite_eq ⟨0, hq0⟩ (2 * p a), h1] at hsplit
      have hqd : (q - 1) * D + (q + 1) * D = 2 * (q * D) := by
        cases q with
        | zero => omega
        | succ q' => simp [Nat.add_mul, Nat.mul_add]; omega
      omega
    have hsum_D : sumFin (fun r : Fin q => if r = ⟨0, hq0⟩ then 0 else D) = (q - 1) * D := by
      have hsplit : sumFin (fun r : Fin q =>
          (if r = ⟨0, hq0⟩ then 0 else D) + (if r = ⟨0, hq0⟩ then D else 0)) =
          sumFin (fun _ : Fin q => D) := by
        apply sumFin_eq; intro r; by_cases hr : r = ⟨0, hq0⟩ <;> simp [hr]
      rw [sumFin_add, sumFin_ite_eq ⟨0, hq0⟩ D, sumFin_const] at hsplit
      cases q with
      | zero => omega
      | succ q' => simp [Nat.succ_mul] at hsplit ⊢; omega
    intro r hr0
    have hr_ne : r ≠ ⟨0, hq0⟩ := fun e => hr0 (congrArg Fin.val e)
    have hdiff_zero : sumFin (fun x : Fin q =>
        (if x = ⟨0, hq0⟩ then 0 else D) -
        (if x = ⟨0, hq0⟩ then 0 else p (finAdd a x) + p (finSub a x))) = 0 := by
      have hadd : sumFin (fun x : Fin q =>
          (if x = ⟨0, hq0⟩ then 0 else p (finAdd a x) + p (finSub a x)) +
          ((if x = ⟨0, hq0⟩ then 0 else D) -
           (if x = ⟨0, hq0⟩ then 0 else p (finAdd a x) + p (finSub a x)))) =
          sumFin (fun x : Fin q => if x = ⟨0, hq0⟩ then 0 else D) := by
        apply sumFin_eq; intro x
        by_cases hx : x = ⟨0, hq0⟩
        · simp [hx]
        · have hx0 : x.val ≠ 0 := fun hv => hx (Fin.ext hv)
          have := hle x hx0; simp only [hx, ite_false]; omega
      rw [sumFin_add, hsum_all, hsum_D] at hadd
      omega
    have hterm := sumFin_le_elem (fun x : Fin q =>
        (if x = ⟨0, hq0⟩ then 0 else D) -
        (if x = ⟨0, hq0⟩ then 0 else p (finAdd a x) + p (finSub a x))) r
    rw [hdiff_zero] at hterm
    simp only [hr_ne, ite_false] at hterm
    have := hle r hr0
    omega
  · intro hpair
    -- Construct the exact star-2-cycle admissible flow at scale `D`!
    let F : Fin q → Fin q → Nat := fun i j =>
      if i = a ∧ j ≠ a then p j
      else if j = a ∧ i ≠ a then p i
      else 0
    let K : Fin q → Nat := fun j => if j = a then D else 0
    refine ⟨F, K, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; simp [F]
    · intro i
      have hsym : ∀ j, F j i = F i j := by
        intro j; simp only [F]
        by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]
      exact sumFin_eq _ _ hsym
    · intro r hr0
      have hne1 : finAdd a r ≠ a := fun e => hr0 ((finAdd_eq_self_iff a r).1 e)
      have hne2 : finSub a r ≠ a := by
        intro e
        have h1 : finAdd (finSub a r) r = finAdd a r := congrArg (fun x => finAdd x r) e
        rw [finAdd_finSub] at h1
        exact hne1 h1.symm
      have heq : ∀ i : Fin q, F i (finAdd i r) =
          (if i = a then p (finAdd a r) else 0) +
          (if i = finSub a r then p (finSub a r) else 0) := by
        intro i
        have hiff : finAdd i r = a ↔ i = finSub a r := by
          constructor
          · intro e; rw [← e, finSub_finAdd]
          · intro e; rw [e, finAdd_finSub]
        by_cases hia : i = a
        · rw [hia]
          have hne_as : a ≠ finSub a r := fun e => hne2 e.symm
          simp [F, hne1, hne_as]
        · by_cases his : i = finSub a r
          · rw [his]
            have hadd_eq : finAdd (finSub a r) r = a := finAdd_finSub a r
            simp [F, hne2, hadd_eq]
          · have hnot : finAdd i r ≠ a := fun e => his (hiff.1 e)
            simp [F, hia, his, hnot]
      rw [sumFin_eq _ _ heq, sumFin_add, sumFin_ite_eq a _, sumFin_ite_eq (finSub a r) _]
      exact hpair r hr0
    · exact sumFin_ite_eq a D
    · intro j
      by_cases hja : j = a
      · rw [hja]
        simp only [K, ite_true]
        have hin : sumFin (fun i => F i a) = sumFin (fun i => if i = a then 0 else p i) := by
          apply sumFin_eq; intro i
          by_cases hij : i = a <;> simp [F, hij]
        rw [hin]
        have h2sum : 2 * sumFin (fun i => if i = a then 0 else p i) = (q - 1) * D := by
          have hbij : sumFin (fun i => if i = a then 0 else p i) =
              sumFin (fun r : Fin q => if r = ⟨0, hq0⟩ then 0 else p (finAdd a r)) := by
            exact (sumFin_bij (fun r => finAdd a r) (fun i => finSub i a)
              (fun r => finSub_finAdd_left a r) (fun i => finAdd_finSub_right a i)
              (fun i => if i = a then 0 else p i)).symm.trans (by
                apply sumFin_eq; intro r
                by_cases hr : r = ⟨0, hq0⟩
                · rw [hr]; simp [finAdd_zero hq0 a]
                · have hne : finAdd a r ≠ a := fun e => hr (Fin.ext ((finAdd_eq_self_iff a r).1 e))
                  simp [hr, hne])
          have hbij2 : sumFin (fun i => if i = a then 0 else p i) =
              sumFin (fun r : Fin q => if r = ⟨0, hq0⟩ then 0 else p (finSub a r)) := by
            exact (sumFin_bij (fun r => finSub a r) (fun i => finSub a i)
              (fun r => finSub_finSub_left a r) (fun i => finSub_finSub_left a i)
              (fun i => if i = a then 0 else p i)).symm.trans (by
                apply sumFin_eq; intro r
                by_cases hr : r = ⟨0, hq0⟩
                · rw [hr]
                  have hs0 : finSub a ⟨0, hq0⟩ = a := by
                    rw [← finAdd_neg_eq_sub]; apply Fin.ext; simp [finNeg, finAdd, Nat.mod_eq_of_lt a.isLt]
                  simp [hs0]
                · have hne : finSub a r ≠ a := by
                    intro e
                    have h1 : finAdd (finSub a r) r = finAdd a r := congrArg (fun x => finAdd x r) e
                    rw [finAdd_finSub] at h1
                    exact hr (Fin.ext ((finAdd_eq_self_iff a r).1 h1.symm))
                  simp [hr, hne])
          have hsum_add : sumFin (fun i => if i = a then 0 else p i) +
              sumFin (fun i => if i = a then 0 else p i) =
              sumFin (fun r : Fin q => if r = ⟨0, hq0⟩ then 0 else D) := by
            calc sumFin (fun i => if i = a then 0 else p i) +
                 sumFin (fun i => if i = a then 0 else p i)
                = sumFin (fun r : Fin q => if r = ⟨0, hq0⟩ then 0 else p (finAdd a r)) +
                  sumFin (fun r : Fin q => if r = ⟨0, hq0⟩ then 0 else p (finSub a r)) :=
                    Eq.trans (congrArg (· + _) hbij) (congrArg (_ + ·) hbij2)
              _ = sumFin (fun r : Fin q =>
                    (if r = ⟨0, hq0⟩ then 0 else p (finAdd a r)) +
                    (if r = ⟨0, hq0⟩ then 0 else p (finSub a r))) := (sumFin_add _ _).symm
              _ = sumFin (fun r : Fin q => if r = ⟨0, hq0⟩ then 0 else D) := by
                    apply sumFin_eq; intro r
                    by_cases hr : r = ⟨0, hq0⟩
                    · simp [hr]
                    · simp only [hr, ite_false]; exact hpair r (fun hv => hr (Fin.ext hv))
          have hsum_D : sumFin (fun r : Fin q => if r = ⟨0, hq0⟩ then 0 else D) = (q - 1) * D := by
            have hsplit : sumFin (fun r : Fin q =>
                (if r = ⟨0, hq0⟩ then 0 else D) + (if r = ⟨0, hq0⟩ then D else 0)) =
                sumFin (fun _ : Fin q => D) := by
              apply sumFin_eq; intro r; by_cases hr : r = ⟨0, hq0⟩ <;> simp [hr]
            rw [sumFin_add, sumFin_ite_eq ⟨0, hq0⟩ D, sumFin_const] at hsplit
            cases q with
            | zero => omega
            | succ q' => simp [Nat.succ_mul] at hsplit ⊢; omega
          omega
        have hqd : 2 * D + (q - 1) * D = (q + 1) * D := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.succ_mul]; omega
        omega
      · simp only [K, hja, ite_false, Nat.zero_add]
        have hin : sumFin (fun i => F i j) = sumFin (fun i => if i = a then p j else 0) := by
          apply sumFin_eq; intro i
          by_cases hia : i = a <;> simp [F, hia, hja]
        rw [hin, sumFin_ite_eq a (p j)]

/-- **Direct transfer of `diff_set_facet` to EVERY finite permutation `vs.Perm (List.range' 1 n)`**
    (for arbitrary `q ≥ 2` and arbitrary `n`, with explicit `O(q)` finite-`n` remainder):
    `2 * ∑_{j ∈ S} cnt j ≤ (q + |S - S|) * (n / q + 2) + 2 * q`. -/
theorem perm_diff_set_bound (q n : Nat) (hq : 2 ≤ q) (vs : List Nat)
    (hp : vs.Perm (List.range' 1 n)) (S : Fin q → Bool) :
    2 * sumFin (fun j : Fin q => if S j then cnt j.val (cols q 0 vs) else 0) ≤
      (q + diffSetSize S) * (n / q + 2) + 2 * q := by
  have hq0 : 0 < q := by omega
  obtain ⟨F, K, p, hflow, herr⟩ := empirical_in_Q q n hq vs hp
  have hfacet := diff_set_facet hq0 hflow S
  have hscale : q * sumFin (fun j : Fin q => if S j then cnt j.val (cols q 0 vs) else 0) ≤
      sumFin (fun j : Fin q => if S j then p j else 0) + q * q := by
    rw [← sumFin_mul_left]
    have h1 : sumFin (fun j : Fin q => q * if S j then cnt j.val (cols q 0 vs) else 0) ≤
        sumFin (fun j : Fin q => (if S j then p j else 0) + q) := by
      apply sumFin_le; intro j
      cases hSj : S j
      · simp
      · simp only [ite_true]; exact (herr j).1
    rw [sumFin_add, sumFin_const] at h1
    exact h1
  have hmul : q * (2 * sumFin (fun j : Fin q => if S j then cnt j.val (cols q 0 vs) else 0)) ≤
      q * ((q + diffSetSize S) * (n / q + 2) + 2 * q) := by
    have hL : q * (2 * sumFin (fun j : Fin q => if S j then cnt j.val (cols q 0 vs) else 0)) =
        2 * (q * sumFin (fun j : Fin q => if S j then cnt j.val (cols q 0 vs) else 0)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    have hR : (q + diffSetSize S) * (q * (n / q + 2)) + 2 * (q * q) =
        q * ((q + diffSetSize S) * (n / q + 2) + 2 * q) := by
      calc (q + diffSetSize S) * (q * (n / q + 2)) + 2 * (q * q)
          = q * ((q + diffSetSize S) * (n / q + 2)) + q * (2 * q) := by
              congr 1
              · rw [← Nat.mul_assoc, Nat.mul_comm (q + diffSetSize S) q, Nat.mul_assoc]
              · calc 2 * (q * q) = (2 * q) * q := (Nat.mul_assoc 2 q q).symm
                  _ = q * (2 * q) := Nat.mul_comm (2 * q) q
        _ = q * ((q + diffSetSize S) * (n / q + 2) + 2 * q) := (Nat.mul_add _ _ _).symm
    omega
  exact Nat.le_of_mul_le_mul_left hmul hq0

/-! ## Section 5: Exact Characterizations for `q = 2, 3, 4, 5` -/

/-! ### 5.1 Exact finite-`n` characterization at `q = 3, n = 3z` (`z ≥ 2`, Theorem 5 of `colour_splits.tex`) -/

private theorem sum_cnt_cols_3 (p : Nat) (vs : List Nat) :
    cnt 0 (cols 3 p vs) + cnt 1 (cols 3 p vs) + cnt 2 (cols 3 p vs) = vs.length + 1 := by
  induction vs generalizing p with
  | nil =>
    simp only [cols, cnt, List.length_nil]
    have hlt : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hlt with h | h | h <;> simp [h]
  | cons v rest ih =>
    simp only [cols, cnt, List.length_cons]
    have hih := ih (p + v)
    have hlt : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hlt with h | h | h <;> simp [h] <;> omega

private theorem cnt_cols_ge_two_of_sum_dvd {q : Nat} (vs : List Nat)
    (hne : vs ≠ []) (hdvd : vs.sum % q = 0) :
    2 ≤ cnt 0 (cols q 0 vs) := by
  have hlast : ∀ (p : Nat) (l : List Nat), ∃ pref, cols q p l = pref ++ [(p + l.sum) % q] := by
    intro p l
    induction l generalizing p with
    | nil => exact ⟨[], by simp [cols]⟩
    | cons v rest ih =>
      obtain ⟨pref, hpref⟩ := ih (p + v)
      refine ⟨(p % q) :: pref, ?_⟩
      simp only [cols, List.sum_cons, List.cons_append]
      rw [hpref, Nat.add_assoc]
  cases vs with
  | nil => exact absurd rfl hne
  | cons v rest =>
    obtain ⟨pref, hpref⟩ := hlast (0 + v) rest
    have hcols : cols q 0 (v :: rest) = (0 % q) :: (pref ++ [(0 + v + rest.sum) % q]) := by
      simp only [cols]; rw [hpref]
    have hsum_eq : 0 + v + rest.sum = (v :: rest).sum := by simp [List.sum_cons]
    rw [hcols, hsum_eq, hdvd, Nat.zero_mod]
    have hcnt_app : ∀ (l1 l2 : List Nat), cnt 0 (l1 ++ l2) = cnt 0 l1 + cnt 0 l2 := by
      intro l1 l2
      induction l1 with
      | nil => simp [cnt]
      | cons x xs ih => simp only [List.cons_append, cnt, ih]; omega
    simp only [cnt, ite_true, hcnt_app]
    omega

private theorem range'_sum_div_3 (z : Nat) : (List.range' 1 (3 * z)).sum % 3 = 0 := by
  have h2 := sum_range' (3 * z)
  have hmod : (2 * (List.range' 1 (3 * z)).sum) % 3 = 0 := by
    rw [h2, Nat.mul_assoc, Nat.mul_mod_right]
  omega

private theorem box3_split (L0 L1 L2 U0 U1 U2 T : Nat)
    (h0 : L0 ≤ U0) (h1 : L1 ≤ U1) (h2 : L2 ≤ U2)
    (hlo : L0 + L1 + L2 ≤ T) (hhi : T ≤ U0 + U1 + U2) :
    ∃ k0 k1 k2 : Nat, L0 ≤ k0 ∧ k0 ≤ U0 ∧ L1 ≤ k1 ∧ k1 ≤ U1 ∧ L2 ≤ k2 ∧ k2 ≤ U2 ∧
      k0 + k1 + k2 = T := by
  by_cases c0 : T ≤ U0 + L1 + L2
  · exact ⟨T - L1 - L2, L1, L2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases c1 : T ≤ U0 + U1 + L2
    · exact ⟨U0, T - U0 - L2, L2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨U0, U1, T - U0 - U1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem clamp_sub (a z : Nat) :
    ∃ L : Nat, (L = 0 ∧ a ≤ z) ∨ (L + z = a ∧ z ≤ a) := by
  by_cases h : z ≤ a
  · exact ⟨a - z, Or.inr ⟨by omega, h⟩⟩
  · exact ⟨0, Or.inl ⟨rfl, by omega⟩⟩

private theorem thm3_build_params (z p0 p1 p2 : Nat) (hz : 2 ≤ z)
    (hsum : p0 + p1 + p2 = 3 * z) (hp0_lo : 1 ≤ p0)
    (hp0_hi : p0 ≤ 2 * z) (hp1_hi : p1 ≤ 2 * z) (hp2_hi : p2 ≤ 2 * z) :
    ∃ k0 k1 k2 a0 a1 a2 x y w : Nat,
      k0 + k1 + k2 = z ∧
      a0 + k0 = p0 ∧ a1 + k1 = p1 ∧ a2 + k2 = p2 ∧
      1 ≤ a0 ∧ (0 < k1 → 1 ≤ a1) ∧ (0 < k2 → 1 ≤ a2) ∧
      x + y = a0 ∧ x + w = a1 ∧ y + w = a2 ∧ x + y + w = z := by
  by_cases hp1 : p1 = 0
  · refine ⟨p0 - z, 0, p2 - z, z, 0, z, 0, z, 0,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  · by_cases hp2 : p2 = 0
    · refine ⟨p0 - z, p1 - z, 0, z, z, 0, z, 0, 0,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
    · obtain ⟨L0, hL0⟩ := clamp_sub p0 z
      obtain ⟨L1, hL1⟩ := clamp_sub p1 z
      obtain ⟨L2, hL2⟩ := clamp_sub p2 z
      have hLsum : L0 + L1 + L2 ≤ z := by
        rcases hL0 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hL1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases hL2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hU0 : L0 ≤ p0 - 1 := by rcases hL0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hU1 : L1 ≤ p1 - 1 := by rcases hL1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hU2 : L2 ≤ p2 - 1 := by rcases hL2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hhi : z ≤ (p0 - 1) + (p1 - 1) + (p2 - 1) := by omega
      obtain ⟨k0, k1, k2, hk0l, hk0u, hk1l, hk1u, hk2l, hk2u, hksum⟩ :=
        box3_split L0 L1 L2 (p0 - 1) (p1 - 1) (p2 - 1) z hU0 hU1 hU2 hLsum hhi
      have ha0_le : p0 ≤ k0 + z := by rcases hL0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have ha1_le : p1 ≤ k1 + z := by rcases hL1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have ha2_le : p2 ≤ k2 + z := by rcases hL2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hA : ∃ a0 a1 a2 : Nat, a0 + k0 = p0 ∧ a1 + k1 = p1 ∧ a2 + k2 = p2 ∧
          1 ≤ a0 ∧ 1 ≤ a1 ∧ 1 ≤ a2 ∧ a0 ≤ z ∧ a1 ≤ z ∧ a2 ≤ z :=
        ⟨p0 - k0, p1 - k1, p2 - k2, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega, by omega, by omega⟩
      obtain ⟨a0, a1, a2, ha0, ha1, ha2, ha0p, ha1p, ha2p, ha0z, ha1z, ha2z⟩ := hA
      exact ⟨k0, k1, k2, a0, a1, a2, z - a2, z - a1, z - a0,
        hksum, ha0, ha1, ha2, ha0p, fun _ => ha1p, fun _ => ha2p,
        by omega, by omega, by omega, by omega⟩

private theorem q3_build_params (D p0 p1 p2 : Nat)
    (hsum : p0 + p1 + p2 = 3 * D) (hp0 : p0 ≤ 2 * D) (hp1 : p1 ≤ 2 * D) (hp2 : p2 ≤ 2 * D) :
    ∃ k0 k1 k2 x y w : Nat,
      k0 + k1 + k2 = D ∧
      x + y + k0 = p0 ∧ x + w + k1 = p1 ∧ y + w + k2 = p2 ∧ x + y + w = D := by
  obtain ⟨L0, hL0⟩ := clamp_sub p0 D
  obtain ⟨L1, hL1⟩ := clamp_sub p1 D
  obtain ⟨L2, hL2⟩ := clamp_sub p2 D
  have hLsum : L0 + L1 + L2 ≤ D := by
    rcases hL0 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hL1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hL2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hU0 : L0 ≤ p0 := by rcases hL0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hU1 : L1 ≤ p1 := by rcases hL1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hU2 : L2 ≤ p2 := by rcases hL2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  obtain ⟨k0, k1, k2, hk0l, hk0u, hk1l, hk1u, hk2l, hk2u, hksum⟩ :=
    box3_split L0 L1 L2 p0 p1 p2 D hU0 hU1 hU2 hLsum (by omega)
  have ha0_le : p0 ≤ k0 + D := by rcases hL0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have ha1_le : p1 ≤ k1 + D := by rcases hL1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have ha2_le : p2 ≤ k2 + D := by rcases hL2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hA : ∃ a0 a1 a2 : Nat, a0 + k0 = p0 ∧ a1 + k1 = p1 ∧ a2 + k2 = p2 ∧
      a0 ≤ D ∧ a1 ≤ D ∧ a2 ≤ D :=
    ⟨p0 - k0, p1 - k1, p2 - k2, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨a0, a1, a2, ha0, ha1, ha2, ha0D, ha1D, ha2D⟩ := hA
  exact ⟨k0, k1, k2, D - a2, D - a1, D - a0, hksum, by omega, by omega, by omega, by omega⟩

private theorem sumFin_2 (f : Fin 2 → Nat) :
    sumFin f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  unfold sumFin
  have hfr : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := by decide
  rw [hfr]; simp [sumList]

private theorem sumFin_3 (f : Fin 3 → Nat) :
    sumFin f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  unfold sumFin
  have hfr : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide
  rw [hfr]; simp [sumList]; omega

/-- **Theorem 5 of `colour_splits.tex` (`thm_three_exact`):**
    for every `z ≥ 2` (`n = 3z`), a triple `(c0, c1, c2)` is the exact colour-count vector
    `(cnt 0, cnt 1, cnt 2)` of a permutation of `{1, …, 3z}` if and only if
    `c0 + c1 + c2 = 3 * z + 1 ∧ 2 ≤ c0 ∧ c0 ≤ 2 * z + 1 ∧ c1 ≤ 2 * z ∧ c2 ≤ 2 * z`. -/
theorem thm_three_exact (z c0 c1 c2 : Nat) (hz : 2 ≤ z) :
    (∃ vs : List Nat, vs.Perm (List.range' 1 (3 * z)) ∧
      cnt 0 (cols 3 0 vs) = c0 ∧ cnt 1 (cols 3 0 vs) = c1 ∧ cnt 2 (cols 3 0 vs) = c2) ↔
    (c0 + c1 + c2 = 3 * z + 1 ∧ 2 ≤ c0 ∧ c0 ≤ 2 * z + 1 ∧ c1 ≤ 2 * z ∧ c2 ≤ 2 * z) := by
  constructor
  · rintro ⟨vs, hp, hc0, hc1, hc2⟩
    have hlen : vs.length = 3 * z := by
      rw [hp.length_eq, List.length_range']
    have hsum_cnt : c0 + c1 + c2 = 3 * z + 1 := by
      rw [← hc0, ← hc1, ← hc2, sum_cnt_cols_3, hlen]
    have hne : vs ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    have hsum_mod : vs.sum % 3 = 0 := by
      rw [perm_sum_eq hp]; exact range'_sum_div_3 z
    have hge2 : 2 ≤ c0 := by
      rw [← hc0]; exact cnt_cols_ge_two_of_sum_dvd vs hne hsum_mod
    have hz_eq : zeros 3 vs = z := by
      rw [zeros_eq_div 3 (3 * z) (by omega) vs hp]
      exact Nat.mul_div_cancel_left z (by omega)
    have hkc := keep_cols 3 vs 0
    have hmov : mov (cols 3 0 vs) = 2 * z := by omega
    have hkeep : keep (cols 3 0 vs) = z := by rw [hkc.1, hz_eq]
    have hhd : ∃ t, cols 3 0 vs = 0 :: t := by
      obtain ⟨t, ht⟩ := cols_head 3 0 vs
      exact ⟨t, by simpa using ht⟩
    obtain ⟨t, ht⟩ := hhd
    have hb0 : c0 ≤ 2 * z + 1 := by
      have hs := cnt_split 0 t 0
      have ha := (arr_le 0 t 0).1 rfl
      have hk := karr_le 0 t 0
      rw [← ht] at hs ha hk
      rw [hkeep] at hk; rw [hmov] at ha; rw [hc0] at hs
      simp only [ite_true] at hs; omega
    have hb1 : c1 ≤ 2 * z := by
      have hs := cnt_split 1 t 0
      have ha := (arr_le 1 t 0).2 (by omega)
      have hk := karr_le 1 t 0
      rw [← ht] at hs ha hk
      rw [hkeep] at hk; rw [hmov] at ha; rw [hc1] at hs
      have hne01 : ¬ (0 = 1) := by omega
      simp only [hne01, ite_false] at hs; omega
    have hb2 : c2 ≤ 2 * z := by
      have hs := cnt_split 2 t 0
      have ha := (arr_le 2 t 0).2 (by omega)
      have hk := karr_le 2 t 0
      rw [← ht] at hs ha hk
      rw [hkeep] at hk; rw [hmov] at ha; rw [hc2] at hs
      have hne02 : ¬ (0 = 2) := by omega
      simp only [hne02, ite_false] at hs; omega
    exact ⟨hsum_cnt, hge2, hb0, hb1, hb2⟩
  · rintro ⟨hsum, hc0_lo, hc0_hi, hc1_hi, hc2_hi⟩
    let p0 := c0 - 1
    let p1 := c1
    let p2 := c2
    obtain ⟨k0, k1, k2, a0, a1, a2, x, y, w, hk_sum, ha0, ha1, ha2, ha0_pos, ha1_pos_of, ha2_pos_of,
            hxy, hxw, hyw, hxyw⟩ :=
      thm3_build_params z p0 p1 p2 hz (by omega) (by omega) (by omega) (by omega) (by omega)
    let F : Fin 3 → Fin 3 → Nat := fun i j =>
      match i.val, j.val with
      | 0, 1 | 1, 0 => x
      | 0, 2 | 2, 0 => y
      | 1, 2 | 2, 1 => w
      | _, _ => 0
    let K : Fin 3 → Nat := fun j =>
      match j.val with
      | 0 => k0
      | 1 => k1
      | _ => k2
    let p : Fin 3 → Nat := fun j =>
      match j.val with
      | 0 => p0
      | 1 => p1
      | _ => p2
    have hflow : AdmissibleFlow 3 z F K p := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i; rcases i with ⟨i, hi⟩
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [F]
      · intro i; rw [sumFin_3, sumFin_3]; rcases i with ⟨i, hi⟩
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [F] <;> omega
      · intro r hr; rw [sumFin_3]; rcases r with ⟨r, hrl⟩; dsimp at hr
        have : r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl <;> simp [F, finAdd] <;> omega
      · rw [sumFin_3]; simp [K]; exact hk_sum
      · intro j; rw [sumFin_3]; rcases j with ⟨j, hj⟩
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [F, K, p] <;> omega
    let v0 : Fin 3 := ⟨0, by omega⟩
    have hconn : ∀ S : Fin 3 → Prop, S v0 →
        (∀ a b, 0 < F a b → (S a ↔ S b)) →
        ∀ u, 0 < sumFin (fun b => F u b) → S u := by
      intro S hS0 hcl u hu
      rw [sumFin_3] at hu
      rcases u with ⟨u, hult⟩
      have : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact hS0
      · by_cases hx : 0 < x
        · exact (hcl ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [F]; exact hx)).1 hS0
        · have hy : 0 < y := by omega
          have hS2 : S ⟨2, by omega⟩ :=
            (hcl ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [F]; exact hy)).1 hS0
          have hw : 0 < w := by simp [F] at hu; omega
          exact (hcl ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp [F]; exact hw)).1 hS2
      · by_cases hy : 0 < y
        · exact (hcl ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [F]; exact hy)).1 hS0
        · have hx : 0 < x := by omega
          have hS1 : S ⟨1, by omega⟩ :=
            (hcl ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [F]; exact hx)).1 hS0
          have hw : 0 < w := by simp [F] at hu; omega
          exact (hcl ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [F]; exact hw)).1 hS1
    obtain ⟨walk, _, hedges⟩ := hierholzer_circuit F v0 hflow.balance hconn
    have hno : ∀ i, walkEdgeCount v0 walk i i = 0 := fun i => by
      rw [hedges i i]; exact hflow.diag_zero i
    have hcov : ∀ j, 0 < K j → (j = v0 ∨ j ∈ walk) := by
      intro j hKj
      rcases j with ⟨j, hj⟩
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · have h1 : 1 ≤ a1 := ha1_pos_of hKj
        by_cases hx : 0 < x
        · have hpos : 0 < walkEdgeCount v0 walk ⟨0, by omega⟩ ⟨1, by omega⟩ := by
            rw [hedges]; simp [F]; exact hx
          exact (walkEdgeCount_mem v0 walk _ _ hpos).2
        · have hw : 0 < w := by omega
          have hpos : 0 < walkEdgeCount v0 walk ⟨2, by omega⟩ ⟨1, by omega⟩ := by
            rw [hedges]; simp [F]; exact hw
          exact (walkEdgeCount_mem v0 walk _ _ hpos).2
      · have h2 : 1 ≤ a2 := ha2_pos_of hKj
        by_cases hy : 0 < y
        · have hpos : 0 < walkEdgeCount v0 walk ⟨0, by omega⟩ ⟨2, by omega⟩ := by
            rw [hedges]; simp [F]; exact hy
          exact (walkEdgeCount_mem v0 walk _ _ hpos).2
        · have hw : 0 < w := by omega
          have hpos : 0 < walkEdgeCount v0 walk ⟨1, by omega⟩ ⟨2, by omega⟩ := by
            rw [hedges]; simp [F]; exact hw
          exact (walkEdgeCount_mem v0 walk _ _ hpos).2
    let rs := emitWalk K v0 walk
    have hlt : ∀ r ∈ rs, r < 3 := emitWalk_lt (by omega) K v0 walk
    have hcnt : ∀ r < 3, resCount 3 r rs = rangeResCount 3 r (3 * z) := by
      intro r hr
      rw [rangeResCount_mul 3 z r (by omega) hr]
      by_cases hr0 : r = 0
      · subst hr0; rw [emitWalk_resCount_zero K v0 walk hno hcov, hflow.keep_budget]
      · have hfin : (⟨r, hr⟩ : Fin 3).val ≠ 0 := hr0
        have hres := emitWalk_resCount_nonzero K v0 walk ⟨r, hr⟩ hfin
        simp only [] at hres
        rw [hres, sumFin_eq _ (fun i => F i (finAdd i ⟨r, hr⟩)) (fun i => hedges i _)]
        exact hflow.step_budget ⟨r, hr⟩ hfin
    obtain ⟨hperm, hcols⟩ := realize_residue_seq 3 (3 * z) (by omega) rs hlt hcnt
    refine ⟨assignValues 3 (fun _ => 0) rs, hperm, ?_, ?_, ?_⟩
    · rw [hcols 0]
      have hc := emitWalk_cols K v0 walk hcov ⟨0, by omega⟩
      have hsum_e : sumFin (fun i => walkEdgeCount v0 walk i ⟨0, by omega⟩) =
          sumFin (fun i => F i ⟨0, by omega⟩) := sumFin_eq _ _ (fun i => hedges i _)
      rw [hsum_e] at hc
      have hcoord := hflow.coord_eq ⟨0, by omega⟩
      change cnt 0 (cols 3 0 (emitWalk K v0 walk)) = c0
      change cnt 0 (cols 3 0 (emitWalk K v0 walk)) = 1 + K ⟨0, by omega⟩ + sumFin (fun i => F i ⟨0, by omega⟩) at hc
      change p0 = K ⟨0, by omega⟩ + sumFin (fun i => F i ⟨0, by omega⟩) at hcoord
      omega
    · rw [hcols 0]
      have hc := emitWalk_cols K v0 walk hcov ⟨1, by omega⟩
      have hsum_e : sumFin (fun i => walkEdgeCount v0 walk i ⟨1, by omega⟩) =
          sumFin (fun i => F i ⟨1, by omega⟩) := sumFin_eq _ _ (fun i => hedges i _)
      rw [hsum_e] at hc
      have hcoord := hflow.coord_eq ⟨1, by omega⟩
      have hne1 : (⟨1, by omega⟩ : Fin 3) ≠ v0 := by
        intro h; have hv := congrArg Fin.val h; dsimp [v0] at hv; omega
      simp only [hne1, ite_false, Nat.zero_add] at hc
      change cnt 1 (cols 3 0 (emitWalk K v0 walk)) = c1
      change cnt 1 (cols 3 0 (emitWalk K v0 walk)) = K ⟨1, by omega⟩ + sumFin (fun i => F i ⟨1, by omega⟩) at hc
      change p1 = K ⟨1, by omega⟩ + sumFin (fun i => F i ⟨1, by omega⟩) at hcoord
      omega
    · rw [hcols 0]
      have hc := emitWalk_cols K v0 walk hcov ⟨2, by omega⟩
      have hsum_e : sumFin (fun i => walkEdgeCount v0 walk i ⟨2, by omega⟩) =
          sumFin (fun i => F i ⟨2, by omega⟩) := sumFin_eq _ _ (fun i => hedges i _)
      rw [hsum_e] at hc
      have hcoord := hflow.coord_eq ⟨2, by omega⟩
      have hne2 : (⟨2, by omega⟩ : Fin 3) ≠ v0 := by
        intro h; have hv := congrArg Fin.val h; dsimp [v0] at hv; omega
      simp only [hne2, ite_false, Nat.zero_add] at hc
      change cnt 2 (cols 3 0 (emitWalk K v0 walk)) = c2
      change cnt 2 (cols 3 0 (emitWalk K v0 walk)) = K ⟨2, by omega⟩ + sumFin (fun i => F i ⟨2, by omega⟩) at hc
      change p2 = K ⟨2, by omega⟩ + sumFin (fun i => F i ⟨2, by omega⟩) at hcoord
      omega

/-! ### 5.2 Exact characterizations of `Q_2` and `Q_3` (Corollary 5 of `colour_splits.tex`) -/

/-- Exact characterization of `Q_2` (`1/4 ≤ p_0 ≤ 3/4`, Corollary 5 of `colour_splits.tex`). -/
theorem Q2_exact_iff (D : Nat) (p : Fin 2 → Nat) :
    InQ 2 (2 * D) (fun j => 2 * p j) ↔
    (p ⟨0, by omega⟩ + p ⟨1, by omega⟩ = 2 * D ∧
     2 * p ⟨0, by omega⟩ ≤ 3 * D ∧ 2 * p ⟨1, by omega⟩ ≤ 3 * D) := by
  constructor
  · rintro ⟨F, K, hf⟩
    have hsum := hf.sum_coords (by omega)
    rw [sumFin_2] at hsum
    have h0 := single_coord_bound (by omega) hf ⟨0, by omega⟩
    have h1 := single_coord_bound (by omega) hf ⟨1, by omega⟩
    omega
  · rintro ⟨hsum, h0, h1⟩
    let F : Fin 2 → Fin 2 → Nat := fun i j => if i.val = j.val then 0 else D
    let K : Fin 2 → Nat := fun j => 2 * p j - D
    refine ⟨F, K, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; simp [F]
    · intro i; rw [sumFin_2, sumFin_2]; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [F]
    · intro r hr; rw [sumFin_2]; rcases r with ⟨r, hrl⟩; dsimp at hr
      have : r = 1 := by omega
      subst this; simp [F, finAdd]; omega
    · rw [sumFin_2]
      change (2 * p ⟨0, by omega⟩ - D) + (2 * p ⟨1, by omega⟩ - D) = 2 * D
      omega
    · intro j; rw [sumFin_2]; rcases j with ⟨j, hj⟩
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · have hF : F ⟨0, by omega⟩ ⟨0, hj⟩ + F ⟨1, by omega⟩ ⟨0, hj⟩ = D := by simp [F]
        rw [hF]; change 2 * p ⟨0, by omega⟩ = (2 * p ⟨0, by omega⟩ - D) + D; omega
      · have hF : F ⟨0, by omega⟩ ⟨1, hj⟩ + F ⟨1, by omega⟩ ⟨1, hj⟩ = D := by simp [F]
        rw [hF]; change 2 * p ⟨1, by omega⟩ = (2 * p ⟨1, by omega⟩ - D) + D; omega

/-- Exact characterization of `Q_3` (`p_i ≤ 2/3`, exact at scale `D`, Corollary 5 of `colour_splits.tex`). -/
theorem Q3_exact_iff (D : Nat) (p : Fin 3 → Nat) :
    InQ 3 D p ↔
    (p ⟨0, by omega⟩ + p ⟨1, by omega⟩ + p ⟨2, by omega⟩ = 3 * D ∧
     p ⟨0, by omega⟩ ≤ 2 * D ∧ p ⟨1, by omega⟩ ≤ 2 * D ∧ p ⟨2, by omega⟩ ≤ 2 * D) := by
  constructor
  · rintro ⟨F, K, hf⟩
    have hsum := hf.sum_coords (by omega)
    rw [sumFin_3] at hsum
    have h0 := single_coord_bound (by omega) hf ⟨0, by omega⟩
    have h1 := single_coord_bound (by omega) hf ⟨1, by omega⟩
    have h2 := single_coord_bound (by omega) hf ⟨2, by omega⟩
    omega
  · rintro ⟨hsum, h0, h1, h2⟩
    obtain ⟨k0, k1, k2, x, y, w, hk_sum, hx0, hx1, hx2, hxyw⟩ :=
      q3_build_params D (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) hsum h0 h1 h2
    let F : Fin 3 → Fin 3 → Nat := fun i j =>
      match i.val, j.val with
      | 0, 1 | 1, 0 => x
      | 0, 2 | 2, 0 => y
      | 1, 2 | 2, 1 => w
      | _, _ => 0
    let K : Fin 3 → Nat := fun j =>
      match j.val with
      | 0 => k0
      | 1 => k1
      | _ => k2
    refine ⟨F, K, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [F]
    · intro i; rw [sumFin_3, sumFin_3]; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [F] <;> omega
    · intro r hr; rw [sumFin_3]; rcases r with ⟨r, hrl⟩; dsimp at hr
      have : r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl <;> simp [F, finAdd] <;> omega
    · rw [sumFin_3]; simp [K]; exact hk_sum
    · intro j; rw [sumFin_3]; rcases j with ⟨j, hj⟩
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · have hR : K ⟨0, hj⟩ + (F ⟨0, by omega⟩ ⟨0, hj⟩ + F ⟨1, by omega⟩ ⟨0, hj⟩ + F ⟨2, by omega⟩ ⟨0, hj⟩) =
            k0 + (x + y) := by simp [F, K]
        rw [hR]; omega
      · have hR : K ⟨1, hj⟩ + (F ⟨0, by omega⟩ ⟨1, hj⟩ + F ⟨1, by omega⟩ ⟨1, hj⟩ + F ⟨2, by omega⟩ ⟨1, hj⟩) =
            k1 + (x + w) := by simp [F, K]
        rw [hR]; omega
      · have hR : K ⟨2, hj⟩ + (F ⟨0, by omega⟩ ⟨2, hj⟩ + F ⟨1, by omega⟩ ⟨2, hj⟩ + F ⟨2, by omega⟩ ⟨2, hj⟩) =
            k2 + (y + w) := by simp [F, K]
        rw [hR]; omega

/-! ### 5.3 Complete 14-Facet Exact Characterization of `Q_4` (New Theorem) -/

private theorem fin4_val3 : (3 : Fin 4).val = 3 := rfl
private theorem fin5_val3 : (3 : Fin 5).val = 3 := rfl
private theorem fin5_val4 : (4 : Fin 5).val = 4 := rfl

private theorem sumFin_4 (f : Fin 4 → Nat) :
    sumFin f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  unfold sumFin
  have hfr : List.finRange 4 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := by decide
  rw [hfr]; simp [sumList]; omega

/-- Exact 14-facet H-representation `H_4(D)` of `Q_4`:
    4 nonnegativity facets (`Nat`), 2 antipodal facets (`p_0+p_2 ≤ 3D`, `p_1+p_3 ≤ 3D`),
    4 adjacent-pair facets (`2(p_j+p_{j+1}) ≤ 7D`), and 4 star facets (`2p_j+p_{j-1}+p_{j+1} ≤ 6D`). -/
def InH4 (D : Nat) (p : Fin 4 → Nat) : Prop :=
  let p0 := p ⟨0, by omega⟩
  let p1 := p ⟨1, by omega⟩
  let p2 := p ⟨2, by omega⟩
  let p3 := p ⟨3, by omega⟩
  p0 + p1 + p2 + p3 = 4 * D ∧
  p0 + p2 ≤ 3 * D ∧ p1 + p3 ≤ 3 * D ∧
  2 * (p0 + p1) ≤ 7 * D ∧ 2 * (p1 + p2) ≤ 7 * D ∧
  2 * (p2 + p3) ≤ 7 * D ∧ 2 * (p3 + p0) ≤ 7 * D ∧
  2 * p0 + p1 + p3 ≤ 6 * D ∧ 2 * p1 + p2 + p0 ≤ 6 * D ∧
  2 * p2 + p3 + p1 ≤ 6 * D ∧ 2 * p3 + p0 + p2 ≤ 6 * D

theorem Q4_subset_H4 (D : Nat) (p : Fin 4 → Nat) (hq4 : InQ 4 D p) : InH4 D p := by
  obtain ⟨F, K, hf⟩ := hq4
  have hsum := hf.sum_coords (by omega)
  rw [sumFin_4] at hsum
  let f0 : Fin 4 := ⟨0, by omega⟩
  let f1 : Fin 4 := ⟨1, by omega⟩
  let f2 : Fin 4 := ⟨2, by omega⟩
  let f3 : Fin 4 := ⟨3, by omega⟩
  have ha0 : p f0 + p f2 ≤ 3 * D := by
    have h := antipodal_facet (h := 2) rfl (by omega) hf f0
    dsimp only at h
    have e : finAdd f0 ⟨2, by omega⟩ = f2 := Fin.ext (by simp [finAdd, f0, f2])
    rw [e] at h; omega
  have ha1 : p f1 + p f3 ≤ 3 * D := by
    have h := antipodal_facet (h := 2) rfl (by omega) hf f1
    dsimp only at h
    have e : finAdd f1 ⟨2, by omega⟩ = f3 := Fin.ext (by simp [finAdd, f1, f3, fin4_val3])
    rw [e] at h; omega
  have hp01 := pair_facet (by omega) hf f0 f1 (by intro h; have hv := congrArg Fin.val h; dsimp [f0, f1] at hv; omega)
  have hp12 := pair_facet (by omega) hf f1 f2 (by intro h; have hv := congrArg Fin.val h; dsimp [f1, f2] at hv; omega)
  have hp23 := pair_facet (by omega) hf f2 f3 (by intro h; have hv := congrArg Fin.val h; dsimp [f2, f3] at hv; omega)
  have hp30 := pair_facet (by omega) hf f3 f0 (by intro h; have hv := congrArg Fin.val h; dsimp [f3, f0] at hv; omega)
  have h1nz : f1.val ≠ 0 := by dsimp [f1]; omega
  have h1ne : f1 ≠ finNeg f1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [f1, finNeg] at hv; omega
  have hs0 : 2 * p f0 + p f1 + p f3 ≤ 6 * D := by
    have h := opposite_pair_star_facet (by omega) hf f0 f1 h1nz h1ne
    have e1 : finAdd f0 f1 = f1 := Fin.ext (by simp [finAdd, f0, f1])
    have e2 : finSub f0 f1 = f3 := Fin.ext (by simp [finSub, f0, f1, f3, fin4_val3])
    rw [e1, e2] at h; omega
  have hs1 : 2 * p f1 + p f2 + p f0 ≤ 6 * D := by
    have h := opposite_pair_star_facet (by omega) hf f1 f1 h1nz h1ne
    have e1 : finAdd f1 f1 = f2 := Fin.ext (by simp [finAdd, f1, f2])
    have e2 : finSub f1 f1 = f0 := Fin.ext (by simp [finSub, f0, f1])
    rw [e1, e2] at h; omega
  have hs2 : 2 * p f2 + p f3 + p f1 ≤ 6 * D := by
    have h := opposite_pair_star_facet (by omega) hf f2 f1 h1nz h1ne
    have e1 : finAdd f2 f1 = f3 := Fin.ext (by simp [finAdd, f2, f1, f3, fin4_val3])
    have e2 : finSub f2 f1 = f1 := Fin.ext (by simp [finSub, f2, f1])
    rw [e1, e2] at h; omega
  have hs3 : 2 * p f3 + p f0 + p f2 ≤ 6 * D := by
    have h := opposite_pair_star_facet (by omega) hf f3 f1 h1nz h1ne
    have e1 : finAdd f3 f1 = f0 := Fin.ext (by simp [finAdd, f3, f1, f0])
    have e2 : finSub f3 f1 = f2 := Fin.ext (by simp [finSub, f3, f1, f2])
    rw [e1, e2] at h; omega
  exact ⟨hsum, ha0, ha1, hp01, hp12, hp23, hp30, hs0, hs1, hs2, hs3⟩

/-- Pure linear helper for `Q_4`: excess `|4a - 4b| - 4D` clamped at `0`, without nested `Nat.sub`. -/
private theorem q4_pair_excess (a b D : Nat) :
    ∃ E : Nat, E % 2 = 0 ∧ E ≤ 4 * a + 4 * b ∧
      4 * a ≤ 4 * b + 4 * D + E ∧ 4 * b ≤ 4 * a + 4 * D + E ∧
      (E = 0 ∨ E + 4 * b + 4 * D = 4 * a ∨ E + 4 * a + 4 * D = 4 * b) := by
  by_cases h1 : b + D ≤ a
  · exact ⟨4 * a - 4 * b - 4 * D, by omega, by omega, by omega, by omega, Or.inr (Or.inl (by omega))⟩
  · by_cases h2 : a + D ≤ b
    · exact ⟨4 * b - 4 * a - 4 * D, by omega, by omega, by omega, by omega, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, by omega, by omega, by omega, by omega, Or.inl rfl⟩

/-- Helper 0 for `Q_4`: choose keeping-budget split `(Sev, Sod)` with `Sev + Sod = 4D` using
    zero nested `Nat.sub` expressions (using all 10 linear facets of `InH4`). -/
private theorem q4_choose_Sev (p0 p1 p2 p3 D : Nat)
    (hsum : p0 + p1 + p2 + p3 = 4 * D)
    (ha02 : p0 + p2 ≤ 3 * D) (ha13 : p1 + p3 ≤ 3 * D)
    (hp01 : 2 * (p0 + p1) ≤ 7 * D) (hp12 : 2 * (p1 + p2) ≤ 7 * D)
    (hp23 : 2 * (p2 + p3) ≤ 7 * D) (hp30 : 2 * (p3 + p0) ≤ 7 * D)
    (hs0 : 2 * p0 + p1 + p3 ≤ 6 * D) (hs1 : 2 * p1 + p2 + p0 ≤ 6 * D)
    (hs2 : 2 * p2 + p3 + p1 ≤ 6 * D) (hs3 : 2 * p3 + p0 + p2 ≤ 6 * D) :
    ∃ Sev Sod : Nat,
      Sev + Sod = 4 * D ∧ Sev % 2 = 0 ∧ Sod % 2 = 0 ∧
      Sev ≤ 4 * p0 + 4 * p2 ∧ Sod ≤ 4 * p1 + 4 * p3 ∧
      4 * p0 + 4 * p2 ≤ Sev + 8 * D ∧ 4 * p1 + 4 * p3 ≤ Sod + 8 * D ∧
      4 * p0 ≤ 4 * p2 + 4 * D + Sev ∧ 4 * p2 ≤ 4 * p0 + 4 * D + Sev ∧
      4 * p1 ≤ 4 * p3 + 4 * D + Sod ∧ 4 * p3 ≤ 4 * p1 + 4 * D + Sod := by
  obtain ⟨Eev, hEev_ev, hEev_le, hEev_02, hEev_20, hEev_cases⟩ := q4_pair_excess p0 p2 D
  obtain ⟨Eod, hEod_ev, hEod_le, hEod_13, hEod_31, hEod_cases⟩ := q4_pair_excess p1 p3 D
  have hEsum : Eev + Eod ≤ 4 * D := by
    rcases hEev_cases with h1 | h1 | h1 <;> rcases hEod_cases with h2 | h2 | h2 <;> omega
  have hEev_12D : Eev + 4 * p1 + 4 * p3 ≤ 12 * D := by
    rcases hEev_cases with h1 | h1 | h1 <;> omega
  have hL_ex : ∃ L : Nat, L % 2 = 0 ∧ L ≤ 4 * D ∧ L ≤ 4 * p0 + 4 * p2 ∧
      4 * p0 + 4 * p2 ≤ L + 8 * D ∧ L + Eod ≤ 4 * D ∧
      4 * D ≤ L + 4 * p1 + 4 * p3 ∧ L + 4 * p1 + 4 * p3 ≤ 12 * D := by
    by_cases hbig : 2 * D ≤ p0 + p2
    · refine ⟨4 * p0 + 4 * p2 - 8 * D, by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
      rcases hEod_cases with h2 | h2 | h2 <;> omega
    · exact ⟨0, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨L, hL_ev, hL_4D, hL_le, hL_8D, hL_Eod, hL_lo13, hL_hi13⟩ := hL_ex
  by_cases hcmp : Eev ≤ L
  · exact ⟨L, 4 * D - L, by omega, hL_ev, by omega, hL_le, by omega, hL_8D, by omega,
           by omega, by omega, by omega, by omega⟩
  · exact ⟨Eev, 4 * D - Eev, by omega, hEev_ev, by omega, hEev_le, by omega, by omega, by omega,
           hEev_02, hEev_20, by omega, by omega⟩

/-- Helper 1 for `Q_4`: balanced split of keeping budget `S` across an antipodal pair `(ta, tb)`
    so the residual in-degrees `(ina, inb)` stay within `4 * D` of each other. -/
private theorem q4_split_pair (ta tb S D : Nat)
    (hta : ta % 2 = 0) (htb : tb % 2 = 0) (hS : S % 2 = 0)
    (hlo1 : ta ≤ tb + 4 * D + S) (hlo2 : tb ≤ ta + 4 * D + S)
    (hhi : S ≤ ta + tb) :
    ∃ ka kb ina inb : Nat,
      ka + kb = S ∧ ka + ina = ta ∧ kb + inb = tb ∧
      ina ≤ inb + 4 * D ∧ inb ≤ ina + 4 * D := by
  have he : ∃ ea eb a0 b0 : Nat,
      ea % 2 = 0 ∧ eb % 2 = 0 ∧ ea + a0 = ta ∧ eb + b0 = tb ∧ ea + eb ≤ S ∧
      a0 ≤ b0 + 4 * D ∧ b0 ≤ a0 + 4 * D := by
    by_cases h1 : tb + 4 * D ≤ ta
    · exact ⟨ta - (tb + 4 * D), 0, tb + 4 * D, tb, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h2 : ta + 4 * D ≤ tb
      · exact ⟨0, tb - (ta + 4 * D), ta, ta + 4 * D, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨0, 0, ta, tb, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨ea, eb, a0, b0, hea_ev, heb_ev, ha0, hb0, heab_le, ha0_le, hb0_le⟩ := he
  let rem := S - (ea + eb)
  have hrem : ea + eb + rem = S := by omega
  have hrem_ev : rem % 2 = 0 := by omega
  have ha0_ev : a0 % 2 = 0 := by omega
  have hb0_ev : b0 % 2 = 0 := by omega
  by_cases hbig : a0 + rem ≤ b0
  · exact ⟨ea, eb + rem, a0, b0 - rem, by omega, ha0, by omega, by omega, by omega⟩
  · by_cases hbig2 : b0 + rem ≤ a0
    · exact ⟨ea + rem, eb, a0 - rem, b0, by omega, by omega, hb0, by omega, by omega⟩
    · have hda : ∃ da : Nat, da ≤ rem ∧ 2 * da + b0 = a0 + rem := by
        refine ⟨(a0 + rem - b0) / 2, by omega, by omega⟩
      obtain ⟨da, hda_le, hda_eq⟩ := hda
      exact ⟨ea + da, eb + (rem - da), a0 - da, b0 - (rem - da),
        by omega, by omega, by omega, by omega, by omega⟩

/-- Helper 2 for `Q_4`: exact 2×2 nonnegative transportation table with equal row and column sums. -/
private theorem q4_transport_2x2 (r0 r1 c0 c1 T : Nat)
    (hr : r0 + r1 = T) (hc : c0 + c1 = T) :
    ∃ aa bb cc dd : Nat,
      aa + dd = r0 ∧ bb + cc = r1 ∧ aa + bb = c0 ∧ cc + dd = c1 ∧
      aa + bb + cc + dd = T := by
  by_cases h : r0 ≤ c0
  · exact ⟨r0, c0 - r0, c1, 0, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨c0, 0, r1, r0 - c0, by omega, by omega, by omega, by omega, by omega⟩

/-- Explicit closed-form symmetric flow witness proving `H_4(D) ⊆ Q_4(4D)` (exact at scale `4D`). -/
theorem H4_subset_Q4_scaled4 (D : Nat) (p : Fin 4 → Nat) (h : InH4 D p) :
    InQ 4 (4 * D) (fun j => 4 * p j) := by
  rcases h with ⟨hsum, ha02, ha13, hp01, hp12, hp23, hp30, hs0, hs1, hs2, hs3⟩
  obtain ⟨Sev, Sod, hSS, hSev_ev, hSod_ev, hSev_hi, hSod_hi, hSev_8D, hSod_8D,
          hSev_02, hSev_20, hSod_13, hSod_31⟩ :=
    q4_choose_Sev (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) (p ⟨3, by omega⟩) D
      hsum ha02 ha13 hp01 hp12 hp23 hp30 hs0 hs1 hs2 hs3
  obtain ⟨k0, k2, in0, in2, hk02, hk0_in, hk2_in, hin0_le, hin2_le⟩ :=
    q4_split_pair (4 * p ⟨0, by omega⟩) (4 * p ⟨2, by omega⟩) Sev D
      (by omega) (by omega) hSev_ev hSev_02 hSev_20 hSev_hi
  obtain ⟨k1, k3, in1, in3, hk13, hk1_in, hk3_in, hin1_le, hin3_le⟩ :=
    q4_split_pair (4 * p ⟨1, by omega⟩) (4 * p ⟨3, by omega⟩) Sod D
      (by omega) (by omega) hSod_ev hSod_13 hSod_31 hSod_hi
  have hef_ex : ∃ e f r0 r1 c0 c1 : Nat,
      e + f = 2 * D ∧ e + r0 = in0 ∧ e + r1 = in2 ∧ f + c0 = in1 ∧ f + c1 = in3 ∧
      r0 + r1 = 4 * D ∧ c0 + c1 = 4 * D := by
    have hin02_ev : (in0 + in2) % 2 = 0 := by omega
    have hin13_ev : (in1 + in3) % 2 = 0 := by omega
    have he_val : ∃ e : Nat, 2 * e + 4 * D = in0 + in2 := ⟨(in0 + in2 - 4 * D) / 2, by omega⟩
    have hf_val : ∃ f : Nat, 2 * f + 4 * D = in1 + in3 := ⟨(in1 + in3 - 4 * D) / 2, by omega⟩
    obtain ⟨e, he⟩ := he_val
    obtain ⟨f, hf⟩ := hf_val
    exact ⟨e, f, in0 - e, in2 - e, in1 - f, in3 - f,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨e, f, r0, r1, c0, c1, hef, hr0_eq, hr1_eq, hc0_eq, hc1_eq, hr_sum, hc_sum⟩ := hef_ex
  obtain ⟨aa, bb, cc, dd, hr0, hr1, hc0, hc1, habcd⟩ :=
    q4_transport_2x2 r0 r1 c0 c1 (4 * D) hr_sum hc_sum
  let F : Fin 4 → Fin 4 → Nat := fun i j =>
    match i.val, j.val with
    | 0, 1 | 1, 0 => aa
    | 1, 2 | 2, 1 => bb
    | 2, 3 | 3, 2 => cc
    | 3, 0 | 0, 3 => dd
    | 0, 2 | 2, 0 => e
    | 1, 3 | 3, 1 => f
    | _, _ => 0
  let K : Fin 4 → Nat := fun j =>
    match j.val with
    | 0 => k0
    | 1 => k1
    | 2 => k2
    | _ => k3
  refine ⟨F, K, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [F]
  · intro i; rw [sumFin_4, sumFin_4]; rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [F, fin4_val3] <;> omega
  · intro r hr; rw [sumFin_4]; rcases r with ⟨r, hrl⟩; dsimp at hr
    have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp [F, finAdd, fin4_val3] <;> omega
  · rw [sumFin_4]; simp [K, fin4_val3]; omega
  · intro j; rw [sumFin_4]; rcases j with ⟨j, hj⟩
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · have hR : K ⟨0, hj⟩ + (F ⟨0, by omega⟩ ⟨0, hj⟩ + F ⟨1, by omega⟩ ⟨0, hj⟩ + F ⟨2, by omega⟩ ⟨0, hj⟩ + F ⟨3, by omega⟩ ⟨0, hj⟩) =
          k0 + (aa + e + dd) := by simp [F, K, fin4_val3]
      rw [hR]; omega
    · have hR : K ⟨1, hj⟩ + (F ⟨0, by omega⟩ ⟨1, hj⟩ + F ⟨1, by omega⟩ ⟨1, hj⟩ + F ⟨2, by omega⟩ ⟨1, hj⟩ + F ⟨3, by omega⟩ ⟨1, hj⟩) =
          k1 + (aa + bb + f) := by simp [F, K, fin4_val3]
      rw [hR]; omega
    · have hR : K ⟨2, hj⟩ + (F ⟨0, by omega⟩ ⟨2, hj⟩ + F ⟨1, by omega⟩ ⟨2, hj⟩ + F ⟨2, by omega⟩ ⟨2, hj⟩ + F ⟨3, by omega⟩ ⟨2, hj⟩) =
          k2 + (e + bb + cc) := by simp [F, K, fin4_val3]
      rw [hR]; omega
    · have hR : K ⟨3, hj⟩ + (F ⟨0, by omega⟩ ⟨3, hj⟩ + F ⟨1, by omega⟩ ⟨3, hj⟩ + F ⟨2, by omega⟩ ⟨3, hj⟩ + F ⟨3, by omega⟩ ⟨3, hj⟩) =
          k3 + (dd + f + cc) := by simp [F, K, fin4_val3]
      rw [hR]; omega

/-- **Exact Polytope Equivalence for `Q_4` (all 14 facets necessary and sufficient):**
    a profile `p / (4D)` lies in the circulation polytope `Q_4` if and only if it satisfies the
    14-facet system `InH4 D p`. -/
theorem Q4_exact_iff (D : Nat) (p : Fin 4 → Nat) :
    (∃ m : Nat, 0 < m ∧ InQ 4 (m * D) (fun j => m * p j)) ↔ InH4 D p := by
  constructor
  · rintro ⟨m, hm, hq4⟩
    have hH := Q4_subset_H4 (m * D) (fun j => m * p j) hq4
    rcases hH with ⟨hsum, ha02, ha13, hp01, hp12, hp23, hp30, hs0, hs1, hs2, hs3⟩
    have cancel : ∀ a b, m * a ≤ m * b → a ≤ b := fun a b hab => Nat.le_of_mul_le_mul_left hab hm
    have cancel_eq : ∀ a b, m * a = m * b → a = b := fun a b hab =>
      Nat.le_antisymm (cancel a b (Nat.le_of_eq hab)) (cancel b a (Nat.le_of_eq hab.symm))
    have hc : ∀ k x, m * (k * x) = k * (m * x) := fun k x => by
      rw [← Nat.mul_assoc, Nat.mul_comm m k, Nat.mul_assoc]
    unfold InH4
    refine ⟨cancel_eq _ _ (by simp only [Nat.mul_add]; rw [hc 4 D]; exact hsum),
            cancel _ _ (by rw [Nat.mul_add, hc 3 D]; exact ha02),
            cancel _ _ (by rw [Nat.mul_add, hc 3 D]; exact ha13),
            cancel _ _ (by rw [hc 2, Nat.mul_add, hc 7 D]; exact hp01),
            cancel _ _ (by rw [hc 2, Nat.mul_add, hc 7 D]; exact hp12),
            cancel _ _ (by rw [hc 2, Nat.mul_add, hc 7 D]; exact hp23),
            cancel _ _ (by rw [hc 2, Nat.mul_add, hc 7 D]; exact hp30),
            cancel _ _ (by rw [Nat.mul_add, Nat.mul_add, hc 2, hc 6 D]; exact hs0),
            cancel _ _ (by rw [Nat.mul_add, Nat.mul_add, hc 2, hc 6 D]; exact hs1),
            cancel _ _ (by rw [Nat.mul_add, Nat.mul_add, hc 2, hc 6 D]; exact hs2),
            cancel _ _ (by rw [Nat.mul_add, Nat.mul_add, hc 2, hc 6 D]; exact hs3)⟩
  · intro h
    exact ⟨4, by omega, H4_subset_Q4_scaled4 D p h⟩

/-! ### 5.4 All 25 Facets and All 40 Vertices of `Q_5` (New Theorem) -/

private theorem sumFin_5 (f : Fin 5 → Nat) :
    sumFin f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
  unfold sumFin
  have hfr : List.finRange 5 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] := by decide
  rw [hfr]; simp [sumList]; omega

/-- All 25 facets of `Q_5`: nonnegativity (5) + all 10 pair facets `p a + p b ≤ 4D`
    + all 10 opposite-pair star facets `2 p a + p (a + r) + p (a - r) ≤ 7D` (`r ∈ {1, 2}`). -/
theorem Q5_facets_necessary (D : Nat) (p : Fin 5 → Nat) (hq5 : InQ 5 D p) :
    sumFin p = 5 * D ∧
    (∀ a b : Fin 5, a ≠ b → p a + p b ≤ 4 * D) ∧
    (∀ a r : Fin 5, r.val ≠ 0 → 2 * p a + p (finAdd a r) + p (finSub a r) ≤ 7 * D) := by
  obtain ⟨F, K, hf⟩ := hq5
  refine ⟨hf.sum_coords (by omega), ?_, ?_⟩
  · intro a b hab
    have hpair := pair_facet (by omega) hf a b hab
    omega
  · intro a r hr0
    have hrne : r ≠ finNeg r := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [finNeg] at hv
      have : r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by omega
      rcases this with h1 | h1 | h1 | h1 <;> omega
    exact opposite_pair_star_facet (by omega) hf a r hr0 hrne

/-- Dihedral closure of `InQ`: shifting and reflecting preserve membership in `Q_q(D)`. -/
theorem InQ_dihedral {q D : Nat} {p : Fin q → Nat} (h : InQ q D p) (s : Fin q) :
    InQ q D (fun j => p (finSub j s)) ∧ InQ q D (fun j => p (finNeg j)) := by
  obtain ⟨F, K, hf⟩ := h
  exact ⟨⟨_, _, hf.shift s⟩, ⟨_, _, hf.neg⟩⟩

/-- All 4 dihedral orbit representatives of the 40 vertices of `Q_5` are realized by exact
    symmetric admissible flows at scale `D = 1`:
    - `v1 = (0, 0, 1, 1, 3) / 5` (10 vertices under `D_5`),
    - `v2 = (0, 0, 1, 2, 2) / 5` (10 vertices under `D_5`),
    - `v3 = (0, 1, 0, 1, 3) / 5` (10 vertices under `D_5`),
    - `v4 = (0, 1, 2, 0, 2) / 5` (10 vertices under `D_5`). -/
theorem Q5_four_orbit_vertices_achievable :
    InQ 5 1 (fun j : Fin 5 => match j.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | _ => 3) ∧
    InQ 5 1 (fun j : Fin 5 => match j.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 2) ∧
    InQ 5 1 (fun j : Fin 5 => match j.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | _ => 3) ∧
    InQ 5 1 (fun j : Fin 5 => match j.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | _ => 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- v1 = (0, 0, 1, 1, 3): 2-cycles (2↔4) [steps 2,3] and (3↔4) [steps 1,4], K = (0,0,0,0,1)
    let F1 : Fin 5 → Fin 5 → Nat := fun i j =>
      match i.val, j.val with
      | 2, 4 | 4, 2 | 3, 4 | 4, 3 => 1
      | _, _ => 0
    let K1 : Fin 5 → Nat := fun j => if j.val = 4 then 1 else 0
    refine ⟨F1, K1, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F1, fin5_val3, fin5_val4]
    · intro i; rw [sumFin_5, sumFin_5]; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F1, fin5_val3, fin5_val4]
    · intro r hr; rw [sumFin_5]; rcases r with ⟨r, hrl⟩; dsimp at hr
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [F1, finAdd, fin5_val3, fin5_val4]
    · rw [sumFin_5]; simp [K1, fin5_val3, fin5_val4]
    · intro j; rw [sumFin_5]; rcases j with ⟨j, hj⟩
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F1, K1, fin5_val3, fin5_val4]
  · -- v2 = (0, 0, 1, 2, 2): same F1, K = (0,0,0,1,0)
    let F2 : Fin 5 → Fin 5 → Nat := fun i j =>
      match i.val, j.val with
      | 2, 4 | 4, 2 | 3, 4 | 4, 3 => 1
      | _, _ => 0
    let K2 : Fin 5 → Nat := fun j => if j.val = 3 then 1 else 0
    refine ⟨F2, K2, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F2, fin5_val3, fin5_val4]
    · intro i; rw [sumFin_5, sumFin_5]; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F2, fin5_val3, fin5_val4]
    · intro r hr; rw [sumFin_5]; rcases r with ⟨r, hrl⟩; dsimp at hr
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [F2, finAdd, fin5_val3, fin5_val4]
    · rw [sumFin_5]; simp [K2, fin5_val3, fin5_val4]
    · intro j; rw [sumFin_5]; rcases j with ⟨j, hj⟩
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F2, K2, fin5_val3, fin5_val4]
  · -- v3 = (0, 1, 0, 1, 3): 2-cycles (3↔4) [steps 1,4] and (1↔4) [steps 3,2], K = (0,0,0,0,1)
    let F3 : Fin 5 → Fin 5 → Nat := fun i j =>
      match i.val, j.val with
      | 3, 4 | 4, 3 | 1, 4 | 4, 1 => 1
      | _, _ => 0
    let K3 : Fin 5 → Nat := fun j => if j.val = 4 then 1 else 0
    refine ⟨F3, K3, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F3, fin5_val3, fin5_val4]
    · intro i; rw [sumFin_5, sumFin_5]; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F3, fin5_val3, fin5_val4]
    · intro r hr; rw [sumFin_5]; rcases r with ⟨r, hrl⟩; dsimp at hr
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [F3, finAdd, fin5_val3, fin5_val4]
    · rw [sumFin_5]; simp [K3, fin5_val3, fin5_val4]
    · intro j; rw [sumFin_5]; rcases j with ⟨j, hj⟩
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F3, K3, fin5_val3, fin5_val4]
  · -- v4 = (0, 1, 2, 0, 2): 2-cycles (1↔2) [steps 1,4] and (2↔4) [steps 2,3], K = (0,0,0,0,1)
    let F4 : Fin 5 → Fin 5 → Nat := fun i j =>
      match i.val, j.val with
      | 1, 2 | 2, 1 | 2, 4 | 4, 2 => 1
      | _, _ => 0
    let K4 : Fin 5 → Nat := fun j => if j.val = 4 then 1 else 0
    refine ⟨F4, K4, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F4, fin5_val3, fin5_val4]
    · intro i; rw [sumFin_5, sumFin_5]; rcases i with ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F4, fin5_val3, fin5_val4]
    · intro r hr; rw [sumFin_5]; rcases r with ⟨r, hrl⟩; dsimp at hr
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [F4, finAdd, fin5_val3, fin5_val4]
    · rw [sumFin_5]; simp [K4, fin5_val3, fin5_val4]
    · intro j; rw [sumFin_5]; rcases j with ⟨j, hj⟩
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [F4, K4, fin5_val3, fin5_val4]

end E34CP

#print axioms E34CP.realize_residue_seq
#print axioms E34CP.attained_of_dvd
#print axioms E34CP.no_attain_even_mov_nonzero_sum
#print axioms E34CP.counterexample_q5_n7
#print axioms E34CP.no_attain_odd_mov_nonzero_sum
#print axioms E34CP.counterexample_q7_n10
#print axioms E34CP.empirical_in_Q
#print axioms E34CP.hierholzer_circuit
#print axioms E34CP.realize_admissible_pos
#print axioms E34CP.realize_admissible_approx
#print axioms E34CP.potential_duality_bound
#print axioms E34CP.diff_set_facet
#print axioms E34CP.star_rigidity_facet
#print axioms E34CP.prop_rigid_iff
#print axioms E34CP.thm_strict
#print axioms E34CP.perm_diff_set_bound
#print axioms E34CP.thm_three_exact
#print axioms E34CP.Q2_exact_iff
#print axioms E34CP.Q3_exact_iff
#print axioms E34CP.Q4_exact_iff
#print axioms E34CP.Q5_facets_necessary
#print axioms E34CP.Q5_four_orbit_vertices_achievable






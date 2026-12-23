/-!
# The cell certificate of the #170 relaxation and its transfer to every `K = r·M`

Init only, no imports. The general part of `RelaxBarrier170.lean` and `RelaxBarrier170M1920.lean`; the note is the
archive's `synthesis/relax170_barrier.md`.

A cell witness is a pair of lists `A = [A_0, …, A_M]` (atoms at `k/M`) and `W = [W_0, …, W_(M−1)]` (cell masses).
`cellC`, `cellE`, `cellD` are its cell sums (`relax170_barrier.md` §1, §4). The theorem `transfer` says: if every
cell sum `min (C s) (C (s + 1)) + E s` (`s < M`) and every boundary sum `D s` (`1 ≤ s ≤ M`) is at least `T`, then for
every `r ≥ 1` the integer weights `U_i = W_⌊i/r⌋ + r·A_k·[i = r·k]`, `i = 0 … r·M` (`blowup`), have sum `r·(ΣA + ΣW)`
and autocorrelation at least `r·T` at every lag `1 … r·M`. So the discrete relaxation has
`λ(r·M) ≤ (ΣA + ΣW)²/(M·T)` for every `r`, the value of the cell witness, with no rounding.
-/

set_option autoImplicit false

namespace E34RT170

/-- `Σ_i X_i · Y_(i+d)`, over the indices where both exist. -/
def dotDrop (X Y : List Nat) (d : Nat) : Nat := (List.zipWith (· * ·) X (Y.drop d)).sum

/-- `C s = Σ_j W_j W_(j+s)`: density against density. -/
def cellC (W : List Nat) (s : Nat) : Nat := dotDrop W W s

/-- `E s = Σ_k A_k W_(k+s) + Σ_j W_j A_(j+s+1)`: an atom against the density on either side. -/
def cellE (A W : List Nat) (s : Nat) : Nat := dotDrop A W s + dotDrop W A (s + 1)

/-- `D s = C s + Σ_k A_k W_(k+s) + Σ_j W_j A_(j+s)`: the lags `r·s` of the transfer. -/
def cellD (A W : List Nat) (s : Nat) : Nat := cellC W s + dotDrop A W s + dotDrop W A s

/-- The autocorrelation of a weight list at lag `d`. -/
def corr (U : List Nat) (d : Nat) : Nat := dotDrop U U d

/-- The transfer to `K = r·M`: `U_i = W_⌊i/r⌋ + r·A_(i/r)` if `r ∣ i`, else `W_⌊i/r⌋`, for `i = 0 … r·M`. -/
def blowup (A W : List Nat) (r : Nat) : List Nat :=
  (List.range (r * W.length + 1)).map
    (fun i => W.getD (i / r) 0 + if i % r = 0 then r * A.getD (i / r) 0 else 0)

/-! ## Chunk checkers for `decide +kernel` -/

/-- The cells `lo, …, lo + c − 1` have `min (C s) (C (s + 1)) + E s ≥ T`. -/
def coverRange (A W : List Nat) (T lo : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => decide (T ≤ min (cellC W (lo + c)) (cellC W (lo + c + 1)) + cellE A W (lo + c))
      && coverRange A W T lo c

/-- The boundary sums `D (lo + 1), …, D (lo + c)` are `≥ T`. -/
def boundRange (A W : List Nat) (T lo : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => decide (T ≤ cellD A W (lo + c + 1)) && boundRange A W T lo c

theorem coverRange_sound (A W : List Nat) (T lo : Nat) : ∀ c, coverRange A W T lo c = true →
    ∀ s, lo ≤ s → s < lo + c → T ≤ min (cellC W s) (cellC W (s + 1)) + cellE A W s := by
  intro c
  induction c with
  | zero => intro _ s h1 h2; omega
  | succ c ih =>
    intro h s h1 h2
    simp only [coverRange, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hs : s = lo + c
    · rw [hs]; exact h.1
    · exact ih h.2 s h1 (by omega)

theorem boundRange_sound (A W : List Nat) (T lo : Nat) : ∀ c, boundRange A W T lo c = true →
    ∀ s, lo < s → s ≤ lo + c → T ≤ cellD A W s := by
  intro c
  induction c with
  | zero => intro _ s h1 h2; omega
  | succ c ih =>
    intro h s h1 h2
    simp only [boundRange, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hs : s = lo + c + 1
    · rw [hs]; exact h.1
    · exact ih h.2 s h1 (by omega)

/-- Two consecutive chunks make one. -/
theorem coverRange_append (A W : List Nat) (T lo c₁ : Nat) (h₁ : coverRange A W T lo c₁ = true) :
    ∀ c₂, coverRange A W T (lo + c₁) c₂ = true → coverRange A W T lo (c₁ + c₂) = true := by
  intro c₂
  induction c₂ with
  | zero => intro _; exact h₁
  | succ c ih =>
    intro h
    show coverRange A W T lo (c₁ + c + 1) = true
    simp only [coverRange, Bool.and_eq_true] at h ⊢
    rw [Nat.add_assoc lo c₁ c] at h
    exact ⟨h.1, ih h.2⟩

theorem boundRange_append (A W : List Nat) (T lo c₁ : Nat) (h₁ : boundRange A W T lo c₁ = true) :
    ∀ c₂, boundRange A W T (lo + c₁) c₂ = true → boundRange A W T lo (c₁ + c₂) = true := by
  intro c₂
  induction c₂ with
  | zero => intro _; exact h₁
  | succ c ih =>
    intro h
    show boundRange A W T lo (c₁ + c + 1) = true
    simp only [boundRange, Bool.and_eq_true] at h ⊢
    rw [Nat.add_assoc lo c₁ c] at h
    exact ⟨h.1, ih h.2⟩

/-! ## Finite sums -/

/-- `Σ_(i < n) f i`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_succ (f : Nat → Nat) (n : Nat) : sumTo f (n + 1) = sumTo f n + f n := rfl

theorem sumTo_succ_left (f : Nat → Nat) (n : Nat) :
    sumTo f (n + 1) = f 0 + sumTo (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo_succ, ih, sumTo_succ]; omega

theorem sumTo_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) : sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_mono (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) : sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumTo_add (f g : Nat → Nat) (n : Nat) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; omega

theorem sumTo_const (c n : Nat) : sumTo (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo_succ, ih, Nat.succ_mul]

theorem sumTo_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumTo (fun i => c * f i) n = c * sumTo f n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih, Nat.mul_add]

/-- A sum with one nonzero term. -/
theorem sumTo_single (k c n : Nat) (hk : k < n) : sumTo (fun i => if i = k then c else 0) n = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumTo_succ]
    by_cases h : k = n
    · subst h
      have h0 : sumTo (fun i => if i = k then c else 0) k = 0 := by
        rw [sumTo_congr _ (fun _ => 0) k (fun i hi => by simp; omega), sumTo_const]; simp
      simp [h0]
    · rw [ih (by omega)]; simp; omega

theorem sumTo_split (f : Nat → Nat) (m n : Nat) :
    sumTo f (m + n) = sumTo f m + sumTo (fun i => f (m + i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumTo f (m + n + 1) = _
    rw [sumTo_succ, ih, sumTo_succ]; omega

/-- Extending a sum by zero terms. -/
theorem sumTo_extend (f : Nat → Nat) (m n : Nat) (hmn : m ≤ n) (h : ∀ i, m ≤ i → i < n → f i = 0) :
    sumTo f n = sumTo f m := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; rfl
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; rfl
    · rw [sumTo_succ, ih (by omega) (fun i h1 h2 => h i h1 (by omega)), h n (by omega) (by omega)]
      exact Nat.add_zero _

/-- Blocks of length `r`. -/
theorem sumTo_blocks (f : Nat → Nat) (r n : Nat) :
    sumTo f (r * n) = sumTo (fun j => sumTo (fun v => f (r * j + v)) r) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [Nat.mul_succ, sumTo_split, ih, sumTo_succ]

/-- Exchanging two finite sums. -/
theorem sumTo_comm (F : Nat → Nat → Nat) (r n : Nat) :
    sumTo (fun j => sumTo (fun v => F j v) r) n = sumTo (fun v => sumTo (fun j => F j v) n) r := by
  induction n with
  | zero => simp [sumTo, sumTo_const]
  | succ n ih =>
    rw [sumTo_succ, ih]
    show _ = sumTo (fun v => sumTo (fun j => F j v) n + F n v) r
    rw [sumTo_add]

/-! ## Lists as sums -/

theorem getD_ge (X : List Nat) (i : Nat) (h : X.length ≤ i) : X.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem getD_drop (Y : List Nat) (d i : Nat) : (Y.drop d).getD i 0 = Y.getD (d + i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem sum_zipWith (X Z : List Nat) :
    (List.zipWith (· * ·) X Z).sum = sumTo (fun i => X.getD i 0 * Z.getD i 0) X.length := by
  induction X generalizing Z with
  | nil => simp [sumTo]
  | cons x xs ih =>
    cases Z with
    | nil =>
      rw [List.zipWith_nil_right, List.sum_nil,
        sumTo_congr _ (fun _ => 0) _ (fun i _ => by simp), sumTo_const]; simp
    | cons z zs =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih zs, List.length_cons, sumTo_succ_left]
      simp

theorem sum_eq_sumTo (X : List Nat) : X.sum = sumTo (fun i => X.getD i 0) X.length := by
  induction X with
  | nil => simp [sumTo]
  | cons x xs ih => rw [List.sum_cons, ih, List.length_cons, sumTo_succ_left]; simp

theorem dotDrop_eq (X Y : List Nat) (d : Nat) :
    dotDrop X Y d = sumTo (fun i => X.getD i 0 * Y.getD (i + d) 0) X.length := by
  unfold dotDrop
  rw [sum_zipWith]
  exact sumTo_congr _ _ _ (fun i _ => by rw [getD_drop, Nat.add_comm d i])

theorem getD_map_range (f : Nat → Nat) (n i : Nat) (h : i < n) : ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

/-! ## The transfer, for functions -/

section Transfer

variable (a w : Nat → Nat) (M r T : Nat)

/-- `u_i = w ⌊i/r⌋ + r·a (i/r)·[r ∣ i]`. -/
def ub (i : Nat) : Nat := w (i / r) + if i % r = 0 then r * a (i / r) else 0

/-- `Σ_(j ≤ M) w_j w_(j+s)`. -/
def Cf (s : Nat) : Nat := sumTo (fun j => w j * w (j + s)) (M + 1)
/-- `Σ_(j ≤ M) a_j w_(j+s)`. -/
def AWf (s : Nat) : Nat := sumTo (fun j => a j * w (j + s)) (M + 1)
/-- `Σ_(j ≤ M) w_j a_(j+s)`. -/
def WAf (s : Nat) : Nat := sumTo (fun j => w j * a (j + s)) (M + 1)

theorem div_mod_block (hr : 0 < r) (j v : Nat) (hv : v < r) : (r * j + v) / r = j ∧ (r * j + v) % r = v := by
  constructor
  · rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hv]; rfl
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem ub_block (hr : 0 < r) (j v : Nat) (hv : v < r) :
    ub a w r (r * j + v) = w j + if v = 0 then r * a j else 0 := by
  unfold ub
  rw [(div_mod_block r hr j v hv).1, (div_mod_block r hr j v hv).2]

/-- Lags `r·s + t` with `0 < t < r`. -/
theorem block_lower_t (hr : 0 < r) (s t j : Nat) (ht0 : 0 < t) (htr : t < r) :
    sumTo (fun v => w j * w (j + s + (if v + t < r then 0 else 1))) r + r * (a j * w (j + s))
      + r * (w j * a (j + (s + 1)))
      ≤ sumTo (fun v => ub a w r (r * j + v) * ub a w r (r * j + v + (r * s + t))) r := by
  -- the two extra terms sit at v = 0 and v = r − t
  have hsplit : sumTo (fun v => w j * w (j + s + (if v + t < r then 0 else 1))) r + r * (a j * w (j + s))
      + r * (w j * a (j + (s + 1)))
      = sumTo (fun v => w j * w (j + s + (if v + t < r then 0 else 1))
          + (if v = 0 then r * (a j * w (j + s)) else 0)
          + (if v = r - t then r * (w j * a (j + (s + 1))) else 0)) r := by
    rw [sumTo_add, sumTo_add, sumTo_single 0 _ r hr, sumTo_single (r - t) _ r (by omega)]
  rw [hsplit]
  apply sumTo_mono
  intro v hv
  rw [ub_block a w r hr j v hv]
  by_cases hlt : v + t < r
  · -- the partner is in block j + s, at offset v + t ≠ 0
    have hidx : r * j + v + (r * s + t) = r * (j + s) + (v + t) := by
      rw [Nat.mul_add]; omega
    rw [hidx, ub_block a w r hr (j + s) (v + t) hlt, ite_eq_left hlt, ite_eq_right (show ¬(v + t = 0) by omega),
      ite_eq_right (show ¬(v = r - t) by omega)]
    by_cases hv0 : v = 0
    · rw [ite_eq_left hv0, ite_eq_left hv0]
      simp only [Nat.add_zero, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
      omega
    · rw [ite_eq_right hv0, ite_eq_right hv0]
      simp only [Nat.add_zero]
      omega
  · -- the partner is in block j + s + 1, at offset v + t − r
    have hidx : r * j + v + (r * s + t) = r * (j + s + 1) + (v + t - r) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have hv0 : ¬(v = 0) := by omega
    rw [hidx, ub_block a w r hr (j + s + 1) (v + t - r) (by omega), ite_eq_right hlt, ite_eq_right hv0, ite_eq_right hv0]
    by_cases hvr : v = r - t
    · rw [ite_eq_left hvr, ite_eq_left (show v + t - r = 0 by omega)]
      simp only [Nat.add_zero, Nat.add_assoc, Nat.mul_add, 
        Nat.mul_left_comm]
      omega
    · rw [ite_eq_right hvr, ite_eq_right (show ¬(v + t - r = 0) by omega)]
      simp only [Nat.add_zero, Nat.add_assoc]
      omega

/-- Lags `r·s`. -/
theorem block_lower_0 (hr : 0 < r) (s j : Nat) :
    r * (w j * w (j + s)) + r * (a j * w (j + s)) + r * (w j * a (j + s))
      ≤ sumTo (fun v => ub a w r (r * j + v) * ub a w r (r * j + v + r * s)) r := by
  have hsplit : r * (w j * w (j + s)) + r * (a j * w (j + s)) + r * (w j * a (j + s))
      = sumTo (fun v => w j * w (j + s)
          + (if v = 0 then r * (a j * w (j + s)) + r * (w j * a (j + s)) else 0)) r := by
    rw [sumTo_add, sumTo_const, sumTo_single 0 _ r hr]; omega
  rw [hsplit]
  apply sumTo_mono
  intro v hv
  rw [ub_block a w r hr j v hv]
  have hidx : r * j + v + r * s = r * (j + s) + v := by rw [Nat.mul_add]; omega
  rw [hidx, ub_block a w r hr (j + s) v hv]
  by_cases hv0 : v = 0
  · rw [ite_eq_left hv0, ite_eq_left hv0, ite_eq_left hv0]
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    omega
  · rw [ite_eq_right hv0, ite_eq_right hv0, ite_eq_right hv0]
    simp only [Nat.add_zero]
    omega

/-- The transfer for functions: every lag `1 ≤ d ≤ r·M` has autocorrelation at least `r·T`. -/
theorem transfer_fun (hr : 0 < r)
    (H1 : ∀ s, s < M → T ≤ min (Cf w M s) (Cf w M (s + 1)) + AWf a w M s + WAf a w M (s + 1))
    (H2 : ∀ s, 1 ≤ s → s ≤ M → T ≤ Cf w M s + AWf a w M s + WAf a w M s)
    (d : Nat) (hd1 : 1 ≤ d) (hdM : d ≤ r * M) :
    r * T ≤ sumTo (fun i => ub a w r i * ub a w r (i + d)) (r * (M + 1)) := by
  rw [sumTo_blocks]
  have hd : r * (d / r) + d % r = d := Nat.div_add_mod d r
  have htr : d % r < r := Nat.mod_lt d hr
  by_cases ht : d % r = 0
  · -- d = r·s with 1 ≤ s ≤ M
    have hs1 : 1 ≤ d / r := by
      rcases Nat.eq_zero_or_pos (d / r) with h | h
      · rw [h, ht] at hd; omega
      · exact h
    have hsM : d / r ≤ M := by
      rcases Nat.lt_or_ge M (d / r) with h | h
      · have : r * (M + 1) ≤ r * (d / r) := Nat.mul_le_mul_left r h
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · exact h
    have hdd : d = r * (d / r) := by omega
    calc r * T ≤ r * (Cf w M (d / r) + AWf a w M (d / r) + WAf a w M (d / r)) :=
          Nat.mul_le_mul_left r (H2 (d / r) hs1 hsM)
      _ = sumTo (fun j => r * (w j * w (j + d / r)) + r * (a j * w (j + d / r))
            + r * (w j * a (j + d / r))) (M + 1) := by
          unfold Cf AWf WAf
          rw [sumTo_add, sumTo_add, sumTo_mul_left, sumTo_mul_left, sumTo_mul_left, Nat.mul_add, Nat.mul_add]
      _ ≤ _ := by
          apply sumTo_mono
          intro j _
          have := block_lower_0 a w r hr (d / r) j
          rw [← hdd] at this
          exact this
  · -- d = r·s + t with 0 < t < r and s < M
    have hsM : d / r < M := by
      rcases Nat.lt_or_ge (d / r) M with h | h
      · exact h
      · have : r * M ≤ r * (d / r) := Nat.mul_le_mul_left r h
        omega
    have hdd : d = r * (d / r) + d % r := hd.symm
    have hmin : r * min (Cf w M (d / r)) (Cf w M (d / r + 1))
        ≤ sumTo (fun v => Cf w M (d / r + (if v + d % r < r then 0 else 1))) r := by
      rw [← sumTo_const]
      · apply sumTo_mono
        intro v _
        by_cases hc : v + d % r < r
        · rw [ite_eq_left hc, Nat.add_zero]; exact Nat.min_le_left _ _
        · rw [ite_eq_right hc]; exact Nat.min_le_right _ _
    calc r * T ≤ r * (min (Cf w M (d / r)) (Cf w M (d / r + 1)) + AWf a w M (d / r)
          + WAf a w M (d / r + 1)) := Nat.mul_le_mul_left r (H1 (d / r) hsM)
      _ = r * min (Cf w M (d / r)) (Cf w M (d / r + 1)) + r * AWf a w M (d / r)
          + r * WAf a w M (d / r + 1) := by rw [Nat.mul_add, Nat.mul_add]
      _ ≤ sumTo (fun v => Cf w M (d / r + (if v + d % r < r then 0 else 1))) r + r * AWf a w M (d / r)
          + r * WAf a w M (d / r + 1) := by omega
      _ = sumTo (fun j => sumTo (fun v => w j * w (j + d / r + (if v + d % r < r then 0 else 1))) r
            + r * (a j * w (j + d / r)) + r * (w j * a (j + (d / r + 1)))) (M + 1) := by
          unfold Cf AWf WAf
          rw [sumTo_add, sumTo_add, sumTo_mul_left, sumTo_mul_left,
            sumTo_comm (fun j v => w j * w (j + d / r + (if v + d % r < r then 0 else 1)))]
          congr 2
          apply sumTo_congr; intro v _; apply sumTo_congr; intro j _; rw [Nat.add_assoc]
      _ ≤ _ := by
          apply sumTo_mono
          intro j _
          have := block_lower_t a w r hr (d / r) (d % r) j (by omega) htr
          rw [← hdd] at this
          exact this

theorem ub_sum (hr : 0 < r) (n : Nat) :
    sumTo (ub a w r) (r * n) = r * (sumTo a n + sumTo w n) := by
  rw [sumTo_blocks]
  rw [sumTo_congr _ (fun j => r * w j + r * a j) n (fun j _ => by
    rw [sumTo_congr _ (fun v => w j + if v = 0 then r * a j else 0) r
      (fun v hv => ub_block a w r hr j v hv), sumTo_add, sumTo_const, sumTo_single 0 _ r hr])]
  rw [sumTo_add, sumTo_mul_left, sumTo_mul_left, Nat.mul_add, Nat.add_comm (r * sumTo w n)]

end Transfer

/-! ## The transfer, for lists -/

/-- **The transfer.** If the cell sums and the boundary sums of a cell witness `(A, W)` are all at least `T`, then
for every `r ≥ 1` the weights `blowup A W r` on `{0, …, r·M}` have sum `r·(ΣA + ΣW)` and autocorrelation at least
`r·T` at every lag `1 … r·M`. -/
theorem transfer (A W : List Nat) (M T r : Nat) (hA : A.length = M + 1) (hW : W.length = M) (hr : 1 ≤ r)
    (H1 : ∀ s, s < M → T ≤ min (cellC W s) (cellC W (s + 1)) + cellE A W s)
    (H2 : ∀ s, 1 ≤ s → s ≤ M → T ≤ cellD A W s) :
    (blowup A W r).length = r * M + 1 ∧ (blowup A W r).sum = r * (A.sum + W.sum) ∧
      ∀ d, 1 ≤ d → d ≤ r * M → r * T ≤ corr (blowup A W r) d := by
  have hr0 : 0 < r := hr
  let a := fun k => A.getD k 0
  let w := fun j => W.getD j 0
  have ha0 : ∀ k, M + 1 ≤ k → a k = 0 := fun k hk => getD_ge A k (by omega)
  have hw0 : ∀ j, M ≤ j → w j = 0 := fun j hj => getD_ge W j (by omega)
  -- the list sums as `sumTo` over `M + 1` terms
  have hC : ∀ s, cellC W s = Cf w M s := by
    intro s; unfold cellC Cf
    rw [dotDrop_eq, hW]
    exact (sumTo_extend _ M (M + 1) (by omega) (fun i h1 _ => by
      show W.getD i 0 * W.getD (i + s) 0 = 0
      rw [getD_ge W i (by omega)]; simp)).symm
  have hAW : ∀ s, dotDrop A W s = AWf a w M s := by
    intro s; unfold AWf; rw [dotDrop_eq, hA]
  have hWA : ∀ s, dotDrop W A s = WAf a w M s := by
    intro s; unfold WAf
    rw [dotDrop_eq, hW]
    exact (sumTo_extend _ M (M + 1) (by omega) (fun i h1 _ => by
      show W.getD i 0 * A.getD (i + s) 0 = 0
      rw [getD_ge W i (by omega)]; simp)).symm
  -- the blown-up list is `ub` on `0 … r·M`, and `ub` vanishes beyond
  have hub0 : ∀ i, r * M + 1 ≤ i → ub a w r i = 0 := by
    intro i hi
    unfold ub
    have hq : M ≤ i / r := (Nat.le_div_iff_mul_le hr0).2 (by rw [Nat.mul_comm]; omega)
    rw [hw0 _ hq]
    by_cases hm : i % r = 0
    · have hdm : r * (i / r) + i % r = i := Nat.div_add_mod i r
      have hq1 : M + 1 ≤ i / r := by
        rcases Nat.lt_or_ge (i / r) (M + 1) with h | h
        · have : r * (i / r) ≤ r * M := Nat.mul_le_mul_left r (by omega)
          omega
        · exact h
      rw [ite_eq_left hm, ha0 _ hq1, Nat.mul_zero]
    · rw [ite_eq_right hm]
  have hget : ∀ i, (blowup A W r).getD i 0 = ub a w r i := by
    intro i
    unfold blowup
    rw [hW]
    by_cases hi : i < r * M + 1
    · rw [getD_map_range _ _ _ hi]; rfl
    · rw [getD_ge _ _ (by rw [List.length_map, List.length_range]; omega), hub0 i (by omega)]
  have hlen : (blowup A W r).length = r * M + 1 := by
    unfold blowup; rw [List.length_map, List.length_range, hW]
  have hext : r * M + 1 ≤ r * (M + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨hlen, ?_, ?_⟩
  · rw [sum_eq_sumTo, hlen, sumTo_congr _ (ub a w r) _ (fun i _ => hget i),
      ← sumTo_extend (ub a w r) (r * M + 1) (r * (M + 1)) hext (fun i h1 _ => hub0 i h1),
      ub_sum a w r hr0 (M + 1), sum_eq_sumTo A, sum_eq_sumTo W, hA, hW]
    congr 2
    exact sumTo_extend _ M (M + 1) (by omega) (fun i h1 _ => hw0 i h1)
  · intro d hd1 hdM
    unfold corr
    rw [dotDrop_eq, hlen, sumTo_congr _ (fun i => ub a w r i * ub a w r (i + d)) _
      (fun i _ => by rw [hget, hget]),
      ← sumTo_extend (fun i => ub a w r i * ub a w r (i + d)) (r * M + 1) (r * (M + 1)) hext
        (fun i h1 _ => by show ub a w r i * ub a w r (i + d) = 0; rw [hub0 i h1]; simp)]
    apply transfer_fun a w M r T hr0 _ _ d hd1 hdM
    · intro s hs
      have := H1 s hs
      rw [hC, hC] at this
      unfold cellE at this
      rw [hAW, hWA] at this
      omega
    · intro s hs1 hs2
      have := H2 s hs1 hs2
      unfold cellD at this
      rw [hC, hAW, hWA] at this
      exact this

end E34RT170

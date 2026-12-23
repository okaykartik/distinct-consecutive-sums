/-
  VarLaneCount.lean — the count of the lane design with unequal blocks at every size (Erdős #34, minimum side,
  2026-12-17; METH-114 proved, CNT-39)

  Scope (SCOPES.md §6): `MIN-ALL`, `MIN-ODD-ALL`, `MIN-5:3` at n ≡ 0, 1 (mod 4), and every affine reading A0·v + B0
  at even sizes. Core Lean 4.37.0, Init only; imports `VarLaneParity`; no `sorry`, no `native_decide`.

  The design (`VarLaneDesign.lean`, CNT-35): B = b^k blocks; block u has M + c·[digitRev b k (V u) < s] lower
  pairs, V = digitVal b k π, W u = 2B − yVal b k π e u; it is a permutation of 1 .. n, n = 2(M·B + c·s).

  The proof that its count is the planar count of the uniform design times a polynomial in k:
  * `Ecnt` (extended values below v), `Xcnt` (extended blocks before position u) and `Hsum` (the value-offset sum
    over the blocks before u) each scale exactly by one digit (`DeltaE_mul`, `Xcnt_mul`, `Hsum_mul`): after
    subtracting the main term (s/B)·(…), the level-(k+1) quantity at b·q is b times the level-k quantity at q,
    with s replaced by s mod b^k. For `Hsum` this is `hterm_block`: over a whole block of b positions the lower
    values π(d) + 1 and the upper values b − e(d) both run over 1 .. b − 1, so only the two top values carry.
    The partial last digit adds a bounded amount, so
    |B·Ecnt − s·v| ≤ 2k·b^(k+1), |B·Xcnt − s·u| ≤ 2k·b^(k+1), |Hsum| ≤ 2k(k+1)·b^(k+2)
    (`DeltaE_bound`, `XiX_bound`, `Hsum_bound`): in units of B, O(k·b) and O(k²·b²).
  * `design_prefix`: the prefix sum up to (block u, pair i, parity p) is
    n·(M·u + c·X(u) + i) + M·(G(u) + p·V u) + c·(R(u) + p·E(V u)) + p·(1 + i),
    G, R the sums over the blocks before u of V + 1 − W and E(V + 1) − E(W); G is the uniform design's planar
    coordinate (`Gsum_eq`) and B·R − s·G = Hsum (`Rsum_Hsum`).
  * `digitRev_design_planar_bound`: every run sum is fixed by the uniform design's planar point (FF, GG, GF, or
    GF reversed), the two run ends' pair indices, and two integers in [−CX, CX] and [−CT, CT]
    (`run_mem_cover`), CX = 4k·b, CT = 4k(k+1)·b² + 4k·b. So, in every affine reading,
      S ≤ (|P_FF| + |P_GG| + 2·|P_GF|)·(2CX + 1)(2CT + 1)(M + c)² + n.
  * `base12_every_n_bound`: with BND-36's base-12 certificate (data copied from `DigitAutomatonBounds.lean`,
    where it is private, and rechecked here by `decide`), at every n ≥ 24 there is a permutation with
      S(n)·10000^k ≤ 8·803100^k·Kb12(k) + 2n·10000^k   (2·12^k ≤ n < 2·12^(k+1)),
    in #34 and in the odd reading 2v + 1: g(n), g_odd(n) = O(n^θ·(log n)³), θ = log_12 80.31 = 1.7650136
    (approximation), at every n. `base12_fiveThree_bound`: the same for a 5:3 permutation at every n ≡ 0, 1
    (mod 4), n ≥ 48 (the two-pair extension, CNT-36).
  * The constants are crude: the bound is below CNT-27's 6·n^(1181/653) only from n ≈ 10^327
    (`synthesis/meth114_check.log`); the exponent is what changes.
-/
import VarLaneParity

open E34OE
open E34DigitAdditiveDefect
open E34DigitAutomatonBounds
open E34VarLane
open E34VarLaneParity
open E34FiveThreeTuples

namespace E34VarLaneCount

/-! ## 1. Sums -/

/-- `sumI f u = f 0 + … + f (u − 1)` in `Int`. -/
def sumI (f : Nat → Int) : Nat → Int
  | 0 => 0
  | u + 1 => sumI f u + f u

theorem sumI_add (f : Nat → Int) (a : Nat) :
    ∀ m, sumI f (a + m) = sumI f a + sumI (fun d => f (a + d)) m
  | 0 => by simp [sumI]
  | m + 1 => by
    show sumI f (a + m) + f (a + m) = sumI f a + (sumI (fun d => f (a + d)) m + f (a + m))
    rw [sumI_add f a m]; omega

theorem sumI_congr (f g : Nat → Int) : ∀ m, (∀ d, d < m → f d = g d) → sumI f m = sumI g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [sumI]
    rw [sumI_congr f g m (fun d hd => h d (by omega)), h m (by omega)]

theorem sumI_eq_sum (f : Nat → Int) : ∀ m, sumI f m = ((List.range m).map f).sum
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ← sumI_eq_sum f m]
    simp [sumI]

theorem perm_sum_int {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- Reindexing a sum by a bijection of `[0, m)`. -/
theorem sumI_perm (f : Nat → Int) (g : Nat → Nat) (m : Nat)
    (hlt : ∀ d, d < m → g d < m) (hinj : ∀ d1 d2, d1 < m → d2 < m → g d1 = g d2 → d1 = d2)
    (hsurj : ∀ v, v < m → ∃ d, d < m ∧ g d = v) :
    sumI (fun d => f (g d)) m = sumI f m := by
  rw [sumI_eq_sum, sumI_eq_sum]
  have hp := map_perm_range m g hlt hinj hsurj
  have e : (List.range m).map (fun d => f (g d)) = ((List.range m).map g).map f := by
    rw [List.map_map]; rfl
  rw [e]
  exact perm_sum_int (hp.map f)

theorem sumI_sub (f g : Nat → Int) : ∀ m, sumI (fun d => f d - g d) m = sumI f m - sumI g m
  | 0 => rfl
  | m + 1 => by simp only [sumI]; rw [sumI_sub f g m]; omega

theorem sumI_add_fn (f g : Nat → Int) : ∀ m, sumI (fun d => f d + g d) m = sumI f m + sumI g m
  | 0 => rfl
  | m + 1 => by simp only [sumI]; rw [sumI_add_fn f g m]; omega

theorem sumI_mul_left (c : Int) (f : Nat → Int) : ∀ m, sumI (fun d => c * f d) m = c * sumI f m
  | 0 => by simp [sumI]
  | m + 1 => by simp only [sumI]; rw [sumI_mul_left c f m, Int.mul_add]

theorem sumI_bound (f : Nat → Int) (C : Int) :
    ∀ m, (∀ d, d < m → -C ≤ f d ∧ f d ≤ C) → -((m : Int) * C) ≤ sumI f m ∧ sumI f m ≤ (m : Int) * C
  | 0, _ => by simp [sumI]
  | m + 1, h => by
    have ih := sumI_bound f C m (fun d hd => h d (by omega))
    have hm := h m (by omega)
    have e : ((m + 1 : Nat) : Int) * C = (m : Int) * C + C := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    simp only [sumI]; rw [e]; omega

theorem offs_add (f : Nat → Nat) (a : Nat) : ∀ m, offs f (a + m) = offs f a + offs (fun d => f (a + d)) m
  | 0 => by simp [offs]
  | m + 1 => by
    show offs f (a + m) + f (a + m) = offs f a + (offs (fun d => f (a + d)) m + f (a + m))
    rw [offs_add f a m]; omega

theorem offs_congr (f g : Nat → Nat) : ∀ m, (∀ d, d < m → f d = g d) → offs f m = offs g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [offs]
    rw [offs_congr f g m (fun d hd => h d (by omega)), h m (by omega)]

theorem offs_le_of_le_one (f : Nat → Nat) (h : ∀ d, f d ≤ 1) : ∀ m, offs f m ≤ m
  | 0 => by simp [offs]
  | m + 1 => by have := offs_le_of_le_one f h m; have := h m; simp only [offs]; omega

theorem offs_affine (M c : Nat) (f : Nat → Nat) : ∀ v, offs (fun t => M + c * f t) v = M * v + c * offs f v
  | 0 => by simp [offs]
  | v + 1 => by
    simp only [offs]; rw [offs_affine M c f v, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega

theorem offs_cast (f : Nat → Nat) : ∀ m, (offs f m : Int) = sumI (fun d => (f d : Int)) m
  | 0 => rfl
  | m + 1 => by simp only [offs, sumI, Int.natCast_add]; rw [offs_cast f m]

theorem offs_indicator (P : Nat → Prop) [DecidablePred P] :
    ∀ m, offs (fun d => if decide (P d) then 1 else 0) m = ((List.range m).filter (fun d => decide (P d))).length
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, ← offs_indicator P m]
    simp only [offs]
    by_cases h : P m <;> simp [h]

/-- Counting `d < m` with `d < σ` or (`d = σ` and `C`). -/
theorem offs_digit_count (σ : Nat) (C : Prop) [Decidable C] :
    ∀ m, offs (fun d => if decide (d < σ ∨ (d = σ ∧ C)) then 1 else 0) m =
      min m σ + (if decide (C ∧ σ < m) then 1 else 0)
  | 0 => by simp [offs]
  | m + 1 => by
    simp only [offs]
    rw [offs_digit_count σ C m]
    by_cases hC : C
    · by_cases h1 : m < σ
      · have h2 : ¬ σ < m := by omega
        have h3 : ¬ σ < m + 1 := by omega
        simp [hC, h1, h2, h3] <;> omega
      · by_cases h4 : m = σ
        · subst h4; simp [hC] <;> omega
        · have h5 : σ < m := by omega
          have h6 : σ < m + 1 := by omega
          simp [hC, h1, h4, h5, h6] <;> omega
    · by_cases h1 : m < σ
      · simp [hC, h1] <;> omega
      · simp [hC, h1] <;> omega

/-! ## 2. The extended counts and their one-digit scaling -/

/-- `1` if value `v` is extended (its `k` base-`b` digits read backwards are below `s`). -/
def ext (b k s v : Nat) : Nat := if decide (digitRev b k v < s) then 1 else 0

/-- Extended values below `v`. -/
def Ecnt (b k s v : Nat) : Nat := offs (ext b k s) v

/-- Extended blocks before position `u` (block `t` is extended when its value `digitVal b k π t` is). -/
def Xcnt (b k : Nat) (pi : Nat → Nat) (s u : Nat) : Nat := offs (fun t => ext b k s (digitVal b k pi t)) u

/-- `B·Ecnt(v) − s·v`, `B = b^k`. -/
def DeltaE (b k s v : Nat) : Int := ((b ^ k : Nat) : Int) * (Ecnt b k s v : Int) - (s : Int) * (v : Int)

/-- `B·Xcnt(u) − s·u`. -/
def XiX (b k : Nat) (pi : Nat → Nat) (s u : Nat) : Int :=
  ((b ^ k : Nat) : Int) * (Xcnt b k pi s u : Int) - (s : Int) * (u : Int)

/-- The upper index of block `u`: `W u = 2B − yVal u`. -/
def Wv (b k : Nat) (pi e : Nat → Nat) (u : Nat) : Nat := 2 * b ^ k - yVal b k pi e u

def hterm (b k : Nat) (pi e : Nat → Nat) (s u : Nat) : Int :=
  DeltaE b k s (digitVal b k pi u + 1) - DeltaE b k s (Wv b k pi e u)

/-- The value-offset sum: `Σ_{u' < u} (DeltaE(V u' + 1) − DeltaE(W u'))`. -/
def Hsum (b k : Nat) (pi e : Nat → Nat) (s u : Nat) : Int := sumI (hterm b k pi e s) u

theorem ext_le_one (b k s v : Nat) : ext b k s v ≤ 1 := by
  unfold ext; split <;> omega

theorem ext_succ (b K s y d : Nat) (hb : 1 ≤ b) (hd : d < b) :
    ext b (K + 1) s (b * y + d) =
      if decide (d < s / b ^ K ∨ (d = s / b ^ K ∧ digitRev b K y < s % b ^ K)) then 1 else 0 := by
  unfold ext
  rw [digitRev_succ_mul_add b K y d hd]
  have hpos : 0 < b ^ K := Nat.one_le_pow K b (by omega)
  have hr := digitRev_lt b hb K y
  by_cases h : d < s / b ^ K ∨ (d = s / b ^ K ∧ digitRev b K y < s % b ^ K)
  · have h' := (lt_split d (digitRev b K y) s (b ^ K) hpos hr).mpr h
    simp [h, h']
  · have h' : ¬ (d * b ^ K + digitRev b K y < s) := fun h'' => h ((lt_split d _ s _ hpos hr).mp h'')
    simp [h, h']

theorem div_mod_digit (b q d : Nat) (hd : d < b) : (b * q + d) / b = q ∧ (b * q + d) % b = d := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega)]; simp [Nat.div_eq_of_lt hd]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hd

theorem top_digit_lt (b K s : Nat) (hb : 1 ≤ b) (hs : s < b ^ (K + 1)) : s / b ^ K < b := by
  have hpos : 0 < b ^ K := Nat.one_le_pow K b (by omega)
  rw [Nat.div_lt_iff_lt_mul hpos]
  rw [Nat.pow_succ] at hs; rw [Nat.mul_comm]; exact hs

/-- One digit of `Ecnt`: `Ecnt_{K+1, s}(b·y) = σ·y + Ecnt_{K, s mod b^K}(y)`, σ the top digit of `s`. -/
theorem Ecnt_mul (b K s : Nat) (hb : 2 ≤ b) (hs : s < b ^ (K + 1)) :
    ∀ y, Ecnt b (K + 1) s (b * y) = (s / b ^ K) * y + Ecnt b K (s % b ^ K) y
  | 0 => by simp [Ecnt, offs]
  | y + 1 => by
    have hσ := top_digit_lt b K s (by omega) hs
    have e1 : b * (y + 1) = b * y + b := by rw [Nat.mul_succ]
    have hcnt : offs (fun d => ext b (K + 1) s (b * y + d)) b =
        s / b ^ K + ext b K (s % b ^ K) y := by
      rw [offs_congr _ _ b (fun d hd => ext_succ b K s y d (by omega) hd), offs_digit_count]
      unfold ext
      by_cases hC : digitRev b K y < s % b ^ K <;> simp [hC, Nat.min_eq_right (Nat.le_of_lt hσ), hσ]
    have ih := Ecnt_mul b K s hb hs y
    unfold Ecnt at ih ⊢
    rw [e1, offs_add, ih, hcnt]
    simp only [offs]
    rw [Nat.mul_succ]; omega

theorem Ecnt_partial (b K s y r : Nat) :
    Ecnt b K s (b * y) ≤ Ecnt b K s (b * y + r) ∧ Ecnt b K s (b * y + r) ≤ Ecnt b K s (b * y) + r := by
  unfold Ecnt
  rw [offs_add]
  have := offs_le_of_le_one (fun d => ext b K s (b * y + d)) (fun d => ext_le_one _ _ _ _) r
  omega

/-- Ring identity behind all three scalings. -/
theorem scale_identity (b P σ s' y E : Int) :
    (P * b) * (σ * y + E) - (P * σ + s') * (b * y) = b * (P * E - s' * y) := by grind

theorem cast_split (b K s : Nat) :
    (s : Int) = ((b ^ K : Nat) : Int) * ((s / b ^ K : Nat) : Int) + ((s % b ^ K : Nat) : Int) := by
  have := Nat.div_add_mod s (b ^ K)
  exact_mod_cast this.symm

theorem DeltaE_mul (b K s : Nat) (hb : 2 ≤ b) (hs : s < b ^ (K + 1)) (y : Nat) :
    DeltaE b (K + 1) s (b * y) = (b : Int) * DeltaE b K (s % b ^ K) y := by
  unfold DeltaE
  rw [Ecnt_mul b K s hb hs y, Nat.pow_succ]
  have hsplit := cast_split b K s
  have e := scale_identity (b : Int) ((b ^ K : Nat) : Int) ((s / b ^ K : Nat) : Int) ((s % b ^ K : Nat) : Int)
    (y : Int) (Ecnt b K (s % b ^ K) y : Int)
  rw [← hsplit] at e
  simp only [Int.natCast_mul, Int.natCast_add] at e ⊢
  rw [← e]

theorem pow_pos' (b K : Nat) (hb : 1 ≤ b) : 0 < b ^ K := Nat.one_le_pow K b (by omega)

/-- The bound behind `DeltaE_bound` and `XiX_bound`, for any count `C K s` that scales by one digit and grows by at
    most one per step: `|b^K·C K s v − s·v| ≤ 2K·b^(K+1)` for `v ≤ b^K`, `s < b^K`. -/
theorem count_scaled_bound (b : Nat) (hb : 2 ≤ b) (C : Nat → Nat → Nat → Nat)
    (h0 : ∀ v, C 0 0 v = 0)
    (hmul : ∀ K s y, s < b ^ (K + 1) → y ≤ b ^ K → C (K + 1) s (b * y) = (s / b ^ K) * y + C K (s % b ^ K) y)
    (hpart : ∀ K s y r, C K s (b * y) ≤ C K s (b * y + r) ∧ C K s (b * y + r) ≤ C K s (b * y) + r) :
    ∀ K s v, s < b ^ K → v ≤ b ^ K →
      -(((2 * K * b ^ (K + 1) : Nat) : Int)) ≤ ((b ^ K : Nat) : Int) * (C K s v : Int) - (s : Int) * (v : Int) ∧
      ((b ^ K : Nat) : Int) * (C K s v : Int) - (s : Int) * (v : Int) ≤ ((2 * K * b ^ (K + 1) : Nat) : Int)
  | 0, s, v, hs, _ => by
    have hs0 : s = 0 := by simp at hs; omega
    subst hs0
    simp [h0]
  | K + 1, s, v, hs, hv => by
    have hpK : 0 < b ^ K := Nat.one_le_pow K b (by omega)
    have hy : v / b ≤ b ^ K := Nat.div_le_of_le_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hv; exact hv)
    have hs' : s % b ^ K < b ^ K := Nat.mod_lt _ hpK
    have ih := count_scaled_bound b hb C h0 hmul hpart K (s % b ^ K) (v / b) hs' hy
    have hv_eq : b * (v / b) + v % b = v := Nat.div_add_mod v b
    have hr : v % b < b := Nat.mod_lt v (by omega)
    have hpt := hpart (K + 1) s (v / b) (v % b)
    rw [hv_eq] at hpt
    -- the one-digit scaling at `b·(v/b)`
    have hmulI : ((b ^ (K + 1) : Nat) : Int) * (C (K + 1) s (b * (v / b)) : Int) - (s : Int) * ((b * (v / b) : Nat) : Int) =
        (b : Int) * (((b ^ K : Nat) : Int) * (C K (s % b ^ K) (v / b) : Int) - ((s % b ^ K : Nat) : Int) * ((v / b : Nat) : Int)) := by
      rw [hmul K s (v / b) hs hy, Nat.pow_succ]
      have hsplit := cast_split b K s
      have e := scale_identity (b : Int) ((b ^ K : Nat) : Int) ((s / b ^ K : Nat) : Int) ((s % b ^ K : Nat) : Int)
        ((v / b : Nat) : Int) (C K (s % b ^ K) (v / b) : Int)
      rw [← hsplit] at e
      simp only [Int.natCast_mul, Int.natCast_add] at e ⊢
      rw [← e]
    have hsplitD : ((b ^ (K + 1) : Nat) : Int) * (C (K + 1) s v : Int) - (s : Int) * (v : Int) =
        (((b ^ (K + 1) : Nat) : Int) * (C (K + 1) s (b * (v / b)) : Int) - (s : Int) * ((b * (v / b) : Nat) : Int)) +
        ((b ^ (K + 1) : Nat) : Int) * ((C (K + 1) s v : Int) - (C (K + 1) s (b * (v / b)) : Int)) -
        (s : Int) * ((v % b : Nat) : Int) := by
      have hvI : (v : Int) = ((b * (v / b) : Nat) : Int) + ((v % b : Nat) : Int) := by exact_mod_cast hv_eq.symm
      rw [hvI, Int.mul_add, Int.mul_sub]; omega
    have hP2 : b ^ (K + 1 + 1) = b ^ (K + 1) * b := Nat.pow_succ b (K + 1)
    have hd0 : (0 : Int) ≤ (C (K + 1) s v : Int) - (C (K + 1) s (b * (v / b)) : Int) := by omega
    have hd1 : (C (K + 1) s v : Int) - (C (K + 1) s (b * (v / b)) : Int) ≤ (b : Int) := by omega
    have hA := Int.mul_le_mul_of_nonneg_left hd1 (Int.natCast_nonneg (b ^ (K + 1)))
    have hA0 := Int.mul_nonneg (Int.natCast_nonneg (b ^ (K + 1))) hd0
    have hB : s * (v % b) ≤ b ^ (K + 1) * b := Nat.mul_le_mul (by omega) (by omega)
    have hBI : (s : Int) * ((v % b : Nat) : Int) ≤ ((b ^ (K + 1) : Nat) : Int) * (b : Int) := by exact_mod_cast hB
    have hB0 : 0 ≤ (s : Int) * ((v % b : Nat) : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hC1 := Int.mul_le_mul_of_nonneg_left ih.2 (Int.natCast_nonneg b)
    have hC2 := Int.mul_le_mul_of_nonneg_left ih.1 (Int.natCast_nonneg b)
    have e1 : (b : Int) * ((2 * K * b ^ (K + 1) : Nat) : Int) =
        2 * (K : Int) * (((b ^ (K + 1) : Nat) : Int) * (b : Int)) := by push_cast; grind
    have e2 : ((2 * (K + 1) * b ^ (K + 1 + 1) : Nat) : Int) =
        2 * (K : Int) * (((b ^ (K + 1) : Nat) : Int) * (b : Int)) + 2 * (((b ^ (K + 1) : Nat) : Int) * (b : Int)) := by
      rw [hP2]; push_cast; grind
    rw [Int.mul_neg, e1] at hC2
    rw [e1] at hC1
    rw [hsplitD, hmulI, e2]
    constructor <;> omega

theorem Ecnt_zero (b v : Nat) : Ecnt b 0 0 v = 0 := by
  have : ∀ m, offs (ext b 0 0) m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [offs, ih, ext]
  exact this v

/-- `|B·Ecnt(v) − s·v| ≤ 2K·b^(K+1)` for `v ≤ b^K`, `s < b^K`. -/
theorem DeltaE_bound (b : Nat) (hb : 2 ≤ b) (K s v : Nat) (hs : s < b ^ K) (hv : v ≤ b ^ K) :
    -(((2 * K * b ^ (K + 1) : Nat) : Int)) ≤ DeltaE b K s v ∧ DeltaE b K s v ≤ ((2 * K * b ^ (K + 1) : Nat) : Int) :=
  count_scaled_bound b hb (fun K s v => Ecnt b K s v) (Ecnt_zero b)
    (fun K s y hs _ => Ecnt_mul b K s hb hs y) (fun K s y r => Ecnt_partial b K s y r) K s v hs hv

theorem DeltaE_zero (b v : Nat) : DeltaE b 0 0 v = 0 := by simp [DeltaE, Ecnt_zero]

theorem digitVal_succ (b K : Nat) (pi : Nat → Nat) (q d : Nat) (hd : d < b) :
    digitVal b (K + 1) pi (b * q + d) = b * digitVal b K pi q + pi d := by
  simp only [digitVal]; rw [(div_mod_digit b q d hd).1, (div_mod_digit b q d hd).2]

/-- One digit of `Xcnt`: `Xcnt_{K+1, s}(b·q) = σ·q + Xcnt_{K, s mod b^K}(q)`. -/
theorem Xcnt_mul (b K s : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (hs : s < b ^ (K + 1)) :
    ∀ q, Xcnt b (K + 1) pi s (b * q) = (s / b ^ K) * q + Xcnt b K pi (s % b ^ K) q
  | 0 => by simp [Xcnt, offs]
  | q + 1 => by
    have hb : 2 ≤ b := hpat.1
    have hσ := top_digit_lt b K s (by omega) hs
    have hcnt : offs (fun d => ext b (K + 1) s (digitVal b (K + 1) pi (b * q + d))) b =
        s / b ^ K + ext b K (s % b ^ K) (digitVal b K pi q) := by
      rw [offs_congr _ (fun d => if decide (pi d < s / b ^ K ∨
          (pi d = s / b ^ K ∧ digitRev b K (digitVal b K pi q) < s % b ^ K)) then 1 else 0) b (fun d hd => by
        rw [digitVal_succ b K pi q d hd, ext_succ b K s _ _ (by omega) (hpat.2.1 d hd)])]
      rw [offs_indicator (fun d => pi d < s / b ^ K ∨
          (pi d = s / b ^ K ∧ digitRev b K (digitVal b K pi q) < s % b ^ K)) b]
      have hc := count_digit b pi hpat.2.1 hpat.2.2.1 hpat.2.2.2.1 (s / b ^ K) hσ
        (decide (digitRev b K (digitVal b K pi q) < s % b ^ K))
      simp only [decide_eq_true_eq] at hc
      rw [hc]; unfold ext; by_cases hC : digitRev b K (digitVal b K pi q) < s % b ^ K <;> simp [hC]
    have ih := Xcnt_mul b K s pi e hpat hs q
    unfold Xcnt at ih ⊢
    have e1 : b * (q + 1) = b * q + b := by rw [Nat.mul_succ]
    rw [e1, offs_add, ih, hcnt]
    simp only [offs]
    rw [Nat.mul_succ]; omega

theorem Xcnt_partial (b K : Nat) (pi : Nat → Nat) (s y r : Nat) :
    Xcnt b K pi s (b * y) ≤ Xcnt b K pi s (b * y + r) ∧ Xcnt b K pi s (b * y + r) ≤ Xcnt b K pi s (b * y) + r := by
  unfold Xcnt
  rw [offs_add]
  have := offs_le_of_le_one (fun d => ext b K s (digitVal b K pi (b * y + d))) (fun d => ext_le_one _ _ _ _) r
  omega

theorem Xcnt_zero (b : Nat) (pi : Nat → Nat) (v : Nat) : Xcnt b 0 pi 0 v = 0 := by
  have : ∀ m, offs (fun t => ext b 0 0 (digitVal b 0 pi t)) m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [offs]; rw [ih]; simp [ext]
  exact this v

/-- `|B·Xcnt(u) − s·u| ≤ 2K·b^(K+1)` for `u ≤ b^K`, `s < b^K`. -/
theorem XiX_bound (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (K s u : Nat) (hs : s < b ^ K)
    (hu : u ≤ b ^ K) :
    -(((2 * K * b ^ (K + 1) : Nat) : Int)) ≤ XiX b K pi s u ∧ XiX b K pi s u ≤ ((2 * K * b ^ (K + 1) : Nat) : Int) :=
  count_scaled_bound b hpat.1 (fun K s v => Xcnt b K pi s v) (Xcnt_zero b pi)
    (fun K s y hs _ => Xcnt_mul b K s pi e hpat hs y) (fun K s y r => Xcnt_partial b K pi s y r) K s u hs hu

/-! ## 3. The value-offset sum scales by one digit -/

/-- The upper index, one digit down: `W(b·q + d)` is `b·W(q)` at the top digit `d = b − 1`, else
    `(b − e d) + b·V(q)`. -/
theorem Wv_succ (b K : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (q d : Nat) (hq : q < b ^ K)
    (hd : d < b) :
    Wv b (K + 1) pi e (b * q + d) =
      if d = b - 1 then b * Wv b K pi e q else (b - e d) + b * digitVal b K pi q := by
  have hb : 2 ≤ b := hpat.1
  have hY := (upperVY_of_pattern b K pi e hpat).2.2.2.1 q hq
  have hV := digitVal_lt b pi e hpat K q hq
  have hpow : b ^ (K + 1) = b * b ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold Wv
  simp only [yVal]
  rw [(div_mod_digit b q d hd).1, (div_mod_digit b q d hd).2]
  by_cases hdb : d = b - 1
  · simp only [hdb, ↓reduceIte]
    rw [Nat.mul_sub, hpow]
    have : b * (2 * b ^ K) = 2 * (b * b ^ K) := by rw [Nat.mul_left_comm]
    rw [this]
  · simp only [hdb, ↓reduceIte]
    have hbV : b * digitVal b K pi q + b ≤ b * b ^ K := by
      have := Nat.mul_le_mul_left b hV; rw [Nat.mul_succ] at this; exact this
    have hed := (hpat.2.2.2.2.1 d (by omega)).1
    rw [hpow]
    omega

theorem Wv_lt (b K : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (u : Nat) (hu : u < b ^ K) :
    Wv b K pi e u < b ^ K := by
  have hY := (upperVY_of_pattern b K pi e hpat).2.2.2.1 u hu
  unfold Wv; omega

/-- The sum over one block of `b` positions: `b` times the term one digit down. -/
theorem hterm_block (b K s : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (hs : s < b ^ (K + 1))
    (q : Nat) (hq : q < b ^ K) :
    sumI (fun d => hterm b (K + 1) pi e s (b * q + d)) b = (b : Int) * hterm b K pi e (s % b ^ K) q := by
  have hb : 2 ≤ b := hpat.1
  let f : Nat → Int := fun r => DeltaE b (K + 1) s (b * digitVal b K pi q + r + 1)
  have hsplit : sumI (fun d => hterm b (K + 1) pi e s (b * q + d)) b =
      sumI (fun d => DeltaE b (K + 1) s (digitVal b (K + 1) pi (b * q + d) + 1)) b -
      sumI (fun d => DeltaE b (K + 1) s (Wv b (K + 1) pi e (b * q + d))) b := by
    unfold hterm; exact sumI_sub _ _ b
  have hb1 : b = (b - 1) + 1 := by omega
  -- part 1: the lower values `b·x + π d + 1`, reindexed by π
  have h1 : sumI (fun d => DeltaE b (K + 1) s (digitVal b (K + 1) pi (b * q + d) + 1)) b =
      sumI f (b - 1) + (b : Int) * DeltaE b K (s % b ^ K) (digitVal b K pi q + 1) := by
    have hc : sumI (fun d => DeltaE b (K + 1) s (digitVal b (K + 1) pi (b * q + d) + 1)) b =
        sumI (fun d => f (pi d)) b :=
      sumI_congr _ _ b (fun d hd => by simp only [f]; rw [digitVal_succ b K pi q d hd])
    rw [hc, sumI_perm f pi b hpat.2.1 hpat.2.2.1 hpat.2.2.2.1]
    rw [hb1]; simp only [sumI]; rw [← hb1]
    have he : b * digitVal b K pi q + (b - 1) + 1 = b * (digitVal b K pi q + 1) := by rw [Nat.mul_succ]; omega
    simp only [f]; rw [he, DeltaE_mul b K s hb hs (digitVal b K pi q + 1)]
  -- part 2: the upper values, `b·x + (b − e d)` for `d < b − 1` and `b·W(q)` at `d = b − 1`
  have h2 : sumI (fun d => DeltaE b (K + 1) s (Wv b (K + 1) pi e (b * q + d))) b =
      sumI f (b - 1) + (b : Int) * DeltaE b K (s % b ^ K) (Wv b K pi e q) := by
    rw [hb1]; simp only [sumI]; rw [← hb1]
    have htop : Wv b (K + 1) pi e (b * q + (b - 1)) = b * Wv b K pi e q := by
      rw [Wv_succ b K pi e hpat q (b - 1) hq (by omega)]; simp
    rw [htop, DeltaE_mul b K s hb hs]
    have hlow : sumI (fun d => DeltaE b (K + 1) s (Wv b (K + 1) pi e (b * q + d))) (b - 1) =
        sumI (fun d => f (b - 1 - e d)) (b - 1) := by
      apply sumI_congr; intro d hd
      have hed := hpat.2.2.2.2.1 d hd
      rw [Wv_succ b K pi e hpat q d hq (by omega)]
      have hne : d ≠ b - 1 := by omega
      simp only [hne, ↓reduceIte, f]
      congr 1; omega
    rw [hlow]
    congr 1
    apply sumI_perm f (fun d => b - 1 - e d) (b - 1)
    · intro d hd; have := hpat.2.2.2.2.1 d hd; omega
    · intro d1 d2 h1' h2' heq
      have e1 := hpat.2.2.2.2.1 d1 h1'; have e2 := hpat.2.2.2.2.1 d2 h2'
      exact hpat.2.2.2.2.2.1 d1 d2 h1' h2' (by omega)
    · intro v hv
      obtain ⟨d, hd, hdv⟩ := hpat.2.2.2.2.2.2 (b - 1 - v) (by omega) (by omega)
      exact ⟨d, hd, by omega⟩
  rw [hsplit, h1, h2]
  unfold hterm
  rw [Int.mul_sub]; omega

/-- One digit of the value-offset sum: `Hsum_{K+1, s}(b·q) = b·Hsum_{K, s mod b^K}(q)`. -/
theorem Hsum_mul (b K s : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (hs : s < b ^ (K + 1)) :
    ∀ q, q ≤ b ^ K → Hsum b (K + 1) pi e s (b * q) = (b : Int) * Hsum b K pi e (s % b ^ K) q
  | 0, _ => by simp [Hsum, sumI]
  | q + 1, hq => by
    have ih := Hsum_mul b K s pi e hpat hs q (by omega)
    have hblk := hterm_block b K s pi e hpat hs q (by omega)
    unfold Hsum at ih hblk ⊢
    have e1 : b * (q + 1) = b * q + b := by rw [Nat.mul_succ]
    rw [e1, sumI_add, ih, hblk]
    simp only [sumI]; rw [Int.mul_add]

/-- `|Hsum(u)| ≤ 2K(K+1)·b^(K+2)` for `u ≤ b^K`, `s < b^K`. -/
theorem Hsum_bound (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ K s u, s < b ^ K → u ≤ b ^ K →
      -(((2 * K * (K + 1) * b ^ (K + 2) : Nat) : Int)) ≤ Hsum b K pi e s u ∧
      Hsum b K pi e s u ≤ ((2 * K * (K + 1) * b ^ (K + 2) : Nat) : Int)
  | 0, s, u, hs, _ => by
    have hs0 : s = 0 := by simp at hs; omega
    subst hs0
    have h := sumI_bound (hterm b 0 pi e 0) 0 u (fun d _ => by simp [hterm, DeltaE_zero])
    simp only [Int.mul_zero] at h
    unfold Hsum; simp; omega
  | K + 1, s, u, hs, hu => by
    have hb : 2 ≤ b := hpat.1
    have hpK : 0 < b ^ K := Nat.one_le_pow K b (by omega)
    have hq : u / b ≤ b ^ K := Nat.div_le_of_le_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hu; exact hu)
    have hs' : s % b ^ K < b ^ K := Nat.mod_lt _ hpK
    have ih := Hsum_bound b pi e hpat K (s % b ^ K) (u / b) hs' hq
    have hu_eq : b * (u / b) + u % b = u := Nat.div_add_mod u b
    have hr : u % b < b := Nat.mod_lt u (by omega)
    -- the partial last digit: each term is at most twice `DeltaE_bound` at level `K + 1`
    let C1 : Int := 2 * ((2 * (K + 1) * b ^ (K + 1 + 1) : Nat) : Int)
    have hterm_bd : ∀ d, d < u % b → -C1 ≤ hterm b (K + 1) pi e s (b * (u / b) + d) ∧
        hterm b (K + 1) pi e s (b * (u / b) + d) ≤ C1 := by
      intro d hd
      have hlt : b * (u / b) + d < b ^ (K + 1) := by omega
      have hV := digitVal_lt b pi e hpat (K + 1) _ hlt
      have hW := Wv_lt b (K + 1) pi e hpat _ hlt
      have h1 := DeltaE_bound b hb (K + 1) s (digitVal b (K + 1) pi (b * (u / b) + d) + 1) hs (by omega)
      have h2 := DeltaE_bound b hb (K + 1) s (Wv b (K + 1) pi e (b * (u / b) + d)) hs (by omega)
      unfold hterm; simp only [C1]; omega
    have hpartial := sumI_bound (fun d => hterm b (K + 1) pi e s (b * (u / b) + d)) C1 (u % b) hterm_bd
    have hmul := Hsum_mul b K s pi e hpat hs (u / b) hq
    have hsplitH : Hsum b (K + 1) pi e s u = Hsum b (K + 1) pi e s (b * (u / b)) +
        sumI (fun d => hterm b (K + 1) pi e s (b * (u / b) + d)) (u % b) := by
      unfold Hsum; conv => lhs; rw [← hu_eq]
      exact sumI_add _ _ _
    have hC1nn : 0 ≤ C1 := by simp only [C1]; omega
    have hrb : ((u % b : Nat) : Int) * C1 ≤ (b : Int) * C1 :=
      Int.mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hr) hC1nn
    have hihU := Int.mul_le_mul_of_nonneg_left ih.2 (Int.natCast_nonneg b)
    have hihL := Int.mul_le_mul_of_nonneg_left ih.1 (Int.natCast_nonneg b)
    have hP : b ^ (K + 1 + 2) = b ^ (K + 2) * b := by
      rw [show K + 1 + 2 = (K + 2) + 1 by omega, Nat.pow_succ]
    have hP' : b ^ (K + 1 + 1) = b ^ (K + 2) := rfl
    have e1 : (b : Int) * ((2 * K * (K + 1) * b ^ (K + 2) : Nat) : Int) =
        2 * (((K * (K + 1) * (b ^ (K + 2) * b)) : Nat) : Int) := by push_cast; grind
    have e2 : (b : Int) * C1 = 4 * ((((K + 1) * (b ^ (K + 2) * b)) : Nat) : Int) := by
      simp only [C1]; rw [hP']; push_cast; grind
    have e3 : ((2 * (K + 1) * (K + 1 + 1) * b ^ (K + 1 + 2) : Nat) : Int) =
        2 * (((K * (K + 1) * (b ^ (K + 2) * b)) : Nat) : Int) + 4 * ((((K + 1) * (b ^ (K + 2) * b)) : Nat) : Int) := by
      rw [hP]; push_cast; grind
    rw [Int.mul_neg, e1] at hihL
    rw [e1] at hihU
    rw [hsplitH, hmul, e3]
    constructor <;> omega

/-! ## 4. The prefix sums of the design -/

theorem rangeSum_getD (L : List Nat) : ∀ t, t ≤ L.length → rangeSum (fun i => L.getD i 0) 0 t = (L.take t).sum
  | 0, _ => by simp [rangeSum]
  | t + 1, h => by
    simp only [rangeSum, Nat.zero_add]
    rw [rangeSum_getD L t (by omega), List.take_add_one, List.sum_append]
    have ht : t < L.length := by omega
    simp [List.getD, ht]

theorem sum_flatMap_range (f : Nat → List Nat) :
    ∀ u, ((List.range u).flatMap f).sum = offs (fun t => (f t).sum) u
  | 0 => rfl
  | u + 1 => by
    rw [List.range_succ, List.flatMap_append, List.sum_append, sum_flatMap_range f u]
    simp [offs]

theorem length_flatMap_range {β : Type} (f : Nat → List β) :
    ∀ u, ((List.range u).flatMap f).length = offs (fun t => (f t).length) u
  | 0 => rfl
  | u + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range f u]
    simp [offs]

theorem flatMap_range_split {β : Type} (f : Nat → List β) (m u : Nat) (hu : u < m) :
    ∃ R, (List.range m).flatMap f = (List.range u).flatMap f ++ (f u ++ R) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = u + (d + 1) := ⟨m - u - 1, by omega⟩
  refine ⟨((List.range d).map (fun x => u + (x + 1))).flatMap f, ?_⟩
  rw [List.range_add, List.flatMap_append, List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem take_flatMap_range {β : Type} (f : Nat → List β) (m u j : Nat) (hu : u < m) (hj : j ≤ (f u).length) :
    ((List.range m).flatMap f).take (((List.range u).flatMap f).length + j) =
      (List.range u).flatMap f ++ (f u).take j := by
  obtain ⟨R, hR⟩ := flatMap_range_split f m u hu
  rw [hR, List.take_length_add_append j, List.take_append_of_le_length hj]

theorem take_pairs (f g : Nat → Nat) (m i p : Nat) (hi : i < m) (hp : p ≤ 1) :
    (((List.range m).flatMap (fun j => [f j, g j])).take (2 * i + p)).sum =
      ((List.range i).flatMap (fun j => [f j, g j])).sum + p * f i := by
  have hlen : ((List.range i).flatMap (fun j => [f j, g j])).length = 2 * i := by
    rw [length_flatMap_range]; exact offs_const 2 i
  have h := take_flatMap_range (fun j => [f j, g j]) m i p hi (by simp; omega)
  rw [hlen] at h
  rw [h, List.sum_append]
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp

/-- A block is a list of pairs `(O + 1 + j, ·)`: the last pair `(O + size, n − O(W u))` has the same first entry. -/
theorem blockL_pairs (n : Nat) (size V W : Nat → Nat) (u : Nat) (h1 : 1 ≤ size (V u)) :
    blockL n size V W u = (List.range (size (V u))).flatMap (fun j =>
      [offs size (V u) + 1 + j,
       if j < size (V u) - 1 then n - offs size (V u) - 1 - j else n - offs size (W u)]) := by
  unfold blockL
  obtain ⟨m, hm⟩ : ∃ m, size (V u) = m + 1 := ⟨size (V u) - 1, by omega⟩
  rw [hm, List.range_succ, List.flatMap_append]
  simp only [Nat.add_sub_cancel, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1
  · apply flatMap_congr_eq
    intro j hj; simp at hj; simp [hj]
  · simp; omega

theorem block_prefix_sum (n : Nat) (size V W : Nat → Nat) (u i p : Nat) (h1 : 1 ≤ size (V u))
    (hi : i < size (V u)) (hp : p ≤ 1) (hn : offs size (V u) + size (V u) ≤ n) :
    ((blockL n size V W u).take (2 * i + p)).sum = i * n + p * (offs size (V u) + 1 + i) := by
  rw [blockL_pairs n size V W u h1, take_pairs _ _ _ i p hi hp]
  rw [pairs_sum i n (fun j => offs size (V u) + 1 + j)
      (fun j => if j < size (V u) - 1 then n - offs size (V u) - 1 - j else n - offs size (W u))
      (fun j hj => by
        have : j < size (V u) - 1 := by omega
        simp only [this, ↓reduceIte]; omega)]

theorem block_length (n : Nat) (size V W : Nat → Nat) (u : Nat) (h1 : 1 ≤ size (V u)) :
    (blockL n size V W u).length = 2 * size (V u) := by
  rw [blockL_pairs n size V W u h1, length_flatMap_range]; exact offs_const 2 _

theorem block_sum (n : Nat) (size V W : Nat → Nat) (u : Nat) (h1 : 1 ≤ size (V u))
    (hn : offs size (V u) + size (V u) ≤ n) (hW : offs size (W u) ≤ n) :
    ((blockL n size V W u).sum : Int) =
      (size (V u) : Int) * (n : Int) + ((offs size (V u) + size (V u) : Nat) : Int) - (offs size (W u) : Int) := by
  unfold blockL
  obtain ⟨m, hm⟩ : ∃ m, size (V u) = m + 1 := ⟨size (V u) - 1, by omega⟩
  rw [List.sum_append, pairs_sum (size (V u) - 1) n (fun i => offs size (V u) + 1 + i)
      (fun i => n - offs size (V u) - 1 - i) (fun i hi => by omega)]
  rw [hm] at hn ⊢
  simp only [Nat.add_sub_cancel, List.sum_cons, List.sum_nil, Nat.add_zero]
  have e : ((m + 1 : Nat) : Int) * (n : Int) = ((m * n : Nat) : Int) + (n : Int) := by
    push_cast; rw [Int.add_mul, Int.one_mul]
  rw [e]; push_cast; omega

/-- The prefix sum of the lane design with unequal blocks, at pair `i`, parity `p` of block `u`:
    the blocks before `u`, then `i` whole pairs (each summing to `n`), then the lower entry `O + 1 + i` if `p = 1`. -/
theorem varLane_prefix (B : Nat) (size V W : Nat → Nat) (hsize : ∀ v, v < B → 1 ≤ size v)
    (hV : ∀ u, u < B → V u < B) (u i p : Nat) (hu : u < B) (hi : i < size (V u)) (hp : p ≤ 1) :
    rangeSum (varLaneSeq B size V W) 0 (2 * (offs (fun t => size (V t)) u + i) + p) =
      offs (fun t => (blockL (2 * offs size B) size V W t).sum) u + i * (2 * offs size B) +
        p * (offs size (V u) + 1 + i) := by
  let n := 2 * offs size B
  let blk := blockL n size V W
  have hlenA : ((List.range u).flatMap blk).length = 2 * offs (fun t => size (V t)) u := by
    rw [length_flatMap_range]
    rw [offs_congr _ (fun t => 0 + 2 * size (V t)) u (fun t ht => by
      simp only [blk]; rw [block_length n size V W t (hsize _ (hV t (by omega)))]; omega)]
    rw [offs_affine]; omega
  have h1 := hsize _ (hV u hu)
  have hj : 2 * i + p ≤ (blk u).length := by
    simp only [blk]; rw [block_length n size V W u h1]; omega
  have htake := take_flatMap_range blk B u (2 * i + p) hu hj
  rw [hlenA] at htake
  obtain ⟨R, hR⟩ := flatMap_range_split blk B u hu
  have hlenL : 2 * (offs (fun t => size (V t)) u + i) + p ≤ (varLaneList B size V W).length := by
    have : varLaneList B size V W = (List.range B).flatMap blk := rfl
    rw [this, hR, List.length_append, List.length_append, hlenA]; omega
  unfold varLaneSeq
  rw [rangeSum_getD _ _ hlenL]
  have e2 : 2 * (offs (fun t => size (V t)) u + i) + p = 2 * offs (fun t => size (V t)) u + (2 * i + p) := by omega
  have : varLaneList B size V W = (List.range B).flatMap blk := rfl
  rw [this, e2, htake, List.sum_append, sum_flatMap_range]
  have hn : offs size (V u) + size (V u) ≤ n := by
    have := offs_mono size (V u + 1) B (hV u hu); simp only [offs] at this; simp only [n]; omega
  simp only [blk]
  rw [block_prefix_sum n size V W u i p h1 hi hp hn]
  simp only [n]; omega

/-! ## 5. The digit-reversed design: prefix sums as planar data plus two bounded remainders -/

/-- Block sizes of the digit-reversed design with extension step `c`: `M + c·[digitRev b k v < s]`. -/
def szF (b k M c s : Nat) (v : Nat) : Nat := M + c * ext b k s v

/-- `G(u) = Σ_{t < u} (V t + 1 − W t)`. -/
def Gsum (b k : Nat) (pi e : Nat → Nat) (u : Nat) : Int :=
  sumI (fun t => ((digitVal b k pi t + 1 : Nat) : Int) - (Wv b k pi e t : Int)) u

/-- `R(u) = Σ_{t < u} (E(V t + 1) − E(W t))`. -/
def Rsum (b k : Nat) (pi e : Nat → Nat) (s u : Nat) : Int :=
  sumI (fun t => (Ecnt b k s (digitVal b k pi t + 1) : Int) - (Ecnt b k s (Wv b k pi e t) : Int)) u

theorem offs_szF (b k M c s v : Nat) : offs (szF b k M c s) v = M * v + c * Ecnt b k s v := by
  unfold szF Ecnt; exact offs_affine M c (ext b k s) v

theorem Qp_eq (b k M c s : Nat) (pi : Nat → Nat) (u : Nat) :
    offs (fun t => szF b k M c s (digitVal b k pi t)) u = M * u + c * Xcnt b k pi s u := by
  unfold szF Xcnt; exact offs_affine M c (fun t => ext b k s (digitVal b k pi t)) u

theorem Ecnt_top (b k s : Nat) (hb : 1 ≤ b) (hs : s ≤ b ^ k) : Ecnt b k s (b ^ k) = s := by
  unfold Ecnt ext
  rw [offs_indicator (fun v => digitRev b k v < s)]
  exact digitRev_count b k s hb hs

theorem Xcnt_top (b k s : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (hs : s ≤ b ^ k) :
    Xcnt b k pi s (b ^ k) = s := by
  have hVY := upperVY_of_pattern b k pi e hpat
  have h := sumI_perm (fun v => (ext b k s v : Int)) (digitVal b k pi) (b ^ k) hVY.1 hVY.2.1 hVY.2.2.1
  have e1 : (Xcnt b k pi s (b ^ k) : Int) = (Ecnt b k s (b ^ k) : Int) := by
    unfold Xcnt Ecnt; rw [offs_cast, offs_cast]; exact h
  have := Ecnt_top b k s (by have := hpat.1; omega) hs
  omega

theorem n_eq (b k M c s : Nat) (hb : 1 ≤ b) (hs : s ≤ b ^ k) :
    2 * offs (szF b k M c s) (b ^ k) = 2 * (M * b ^ k + c * s) := by
  rw [offs_szF, Ecnt_top b k s hb hs]

theorem szF_pos (b k M c s v : Nat) (hM : 1 ≤ M) : 1 ≤ szF b k M c s v := by unfold szF; omega

theorem szF_le (b k M c s v : Nat) : szF b k M c s v ≤ M + c := by
  unfold szF; have := ext_le_one b k s v
  have : c * ext b k s v ≤ c * 1 := Nat.mul_le_mul_left c this
  omega

/-- The blocks before `u` sum to `n·(M·u + c·X(u)) + M·G(u) + c·R(u)`. -/
theorem Pblk_eq (b k M c s : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (hM : 1 ≤ M) :
    ∀ u, u ≤ b ^ k →
      (offs (fun t => (blockL (2 * offs (szF b k M c s) (b ^ k)) (szF b k M c s) (digitVal b k pi)
          (Wv b k pi e) t).sum) u : Int) =
        ((2 * offs (szF b k M c s) (b ^ k) : Nat) : Int) * ((M * u + c * Xcnt b k pi s u : Nat) : Int) +
          (M : Int) * Gsum b k pi e u + (c : Int) * Rsum b k pi e s u
  | 0, _ => by simp [offs, Xcnt, Gsum, Rsum, sumI]
  | u + 1, hu => by
    have ih := Pblk_eq b k M c s pi e hpat hM u (by omega)
    have hVY := upperVY_of_pattern b k pi e hpat
    have hVu : digitVal b k pi u < b ^ k := hVY.1 u (by omega)
    have hWu : Wv b k pi e u < b ^ k := Wv_lt b k pi e hpat u (by omega)
    let n := 2 * offs (szF b k M c s) (b ^ k)
    have hn1 : offs (szF b k M c s) (digitVal b k pi u) + szF b k M c s (digitVal b k pi u) ≤ n := by
      have := offs_mono (szF b k M c s) (digitVal b k pi u + 1) (b ^ k) hVu
      simp only [offs] at this; simp only [n]; omega
    have hn2 : offs (szF b k M c s) (Wv b k pi e u) ≤ n := by
      have := offs_mono (szF b k M c s) (Wv b k pi e u) (b ^ k) (by omega); simp only [n]; omega
    have hblk := block_sum n (szF b k M c s) (digitVal b k pi) (Wv b k pi e) u (szF_pos b k M c s _ hM) hn1 hn2
    have hO1 : offs (szF b k M c s) (digitVal b k pi u) + szF b k M c s (digitVal b k pi u) =
        M * (digitVal b k pi u + 1) + c * Ecnt b k s (digitVal b k pi u + 1) := by
      rw [← offs_szF]; rfl
    have hO2 := offs_szF b k M c s (Wv b k pi e u)
    rw [hO1, hO2] at hblk
    have hX : Xcnt b k pi s (u + 1) = Xcnt b k pi s u + ext b k s (digitVal b k pi u) := rfl
    simp only [offs, Int.natCast_add]
    rw [ih, hblk, hX]
    simp only [Gsum, Rsum, sumI, szF]
    push_cast
    grind

/-- `B·R(u) − s·G(u)` is the value-offset sum. -/
theorem Rsum_Hsum (b k s : Nat) (pi e : Nat → Nat) :
    ∀ u, ((b ^ k : Nat) : Int) * Rsum b k pi e s u - (s : Int) * Gsum b k pi e u = Hsum b k pi e s u
  | 0 => by simp [Rsum, Gsum, Hsum, sumI]
  | u + 1 => by
    have ih := Rsum_Hsum b k s pi e u
    simp only [Rsum, Gsum, Hsum, sumI] at ih ⊢
    rw [← ih]
    simp only [hterm, DeltaE]
    push_cast
    grind

theorem minDigit_step (b k : Nat) (pi e : Nat → Nat) (j : Nat) :
    rangeSum (minDigitSeq b k pi e) 0 (2 * j + 1) = rangeSum (minDigitSeq b k pi e) 0 (2 * j) + 1 + digitVal b k pi j ∧
    rangeSum (minDigitSeq b k pi e) 0 (2 * (j + 1)) =
      rangeSum (minDigitSeq b k pi e) 0 (2 * j + 1) + yVal b k pi e j := by
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  have h3 : (2 * j) / 2 = j := by omega
  have h4 : (2 * j + 1) / 2 = j := by omega
  constructor
  · show rangeSum (minDigitSeq b k pi e) 0 (2 * j) + minDigitSeq b k pi e (0 + 2 * j) = _
    simp only [Nat.zero_add, minDigitSeq, xVal, h1, h3, ↓reduceIte]; omega
  · show rangeSum (minDigitSeq b k pi e) 0 (2 * j + 1) + minDigitSeq b k pi e (0 + (2 * j + 1)) = _
    simp only [Nat.zero_add, minDigitSeq, h2, h4]; simp

/-- `G(u) = F(u) − 2B·u`, `F` the even prefix sums of `minDigitSeq` (`digitSum` of `wF`). -/
theorem Gsum_eq (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ u, u < b ^ k → Gsum b k pi e u = (digitSum b (wF b k pi e) k u : Int) - 2 * ((b ^ k : Nat) : Int) * (u : Int)
  | 0, h => by
    have := minDigit_prefix_F b pi e hpat k 0 h
    simp [rangeSum] at this
    simp [Gsum, sumI, ← this]
  | u + 1, h => by
    have ih := Gsum_eq b k pi e hpat u (by omega)
    have hF1 := minDigit_prefix_F b pi e hpat k (u + 1) h
    have hF0 := minDigit_prefix_F b pi e hpat k u (by omega)
    have hst := minDigit_step b k pi e u
    have hY := (upperVY_of_pattern b k pi e hpat).2.2.2.1 u (by omega)
    have hF : (digitSum b (wF b k pi e) k (u + 1) : Int) =
        (digitSum b (wF b k pi e) k u : Int) + 1 + (digitVal b k pi u : Int) + (yVal b k pi e u : Int) := by
      rw [← hF1, ← hF0]; omega
    simp only [Gsum, sumI] at ih ⊢
    rw [ih, hF]
    unfold Wv
    have hWc : ((2 * b ^ k - yVal b k pi e u : Nat) : Int) = 2 * ((b ^ k : Nat) : Int) - (yVal b k pi e u : Int) := by
      omega
    rw [hWc]; push_cast; grind

/-- The odd prefix sums: `digitSum wG = digitSum wF + V`. -/
theorem wG_eq (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (u : Nat) (hu : u < b ^ k) :
    digitSum b (wG b k pi e) k u = digitSum b (wF b k pi e) k u + digitVal b k pi u := by
  have hG := minDigit_prefix_G b k pi e hpat u hu
  have hF := minDigit_prefix_F b pi e hpat k u hu
  have hst := (minDigit_step b k pi e u).1
  omega

/-- The prefix sum at (block `u`, pair `i`, parity `p`):
    `n·(M·u + c·X(u) + i) + M·(G(u) + p·V u) + c·(R(u) + p·E(V u)) + p·(1 + i)`. -/
theorem design_prefix (b k M c s : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (hM : 1 ≤ M)
    (u i p : Nat) (hu : u < b ^ k) (hi : i < szF b k M c s (digitVal b k pi u)) (hp : p ≤ 1) :
    (rangeSum (varLaneSeq (b ^ k) (szF b k M c s) (digitVal b k pi) (Wv b k pi e)) 0
        (2 * (M * u + c * Xcnt b k pi s u + i) + p) : Int) =
      ((2 * offs (szF b k M c s) (b ^ k) : Nat) : Int) * ((M * u + c * Xcnt b k pi s u + i : Nat) : Int) +
        (M : Int) * (Gsum b k pi e u + (p : Int) * (digitVal b k pi u : Int)) +
        (c : Int) * (Rsum b k pi e s u + (p : Int) * (Ecnt b k s (digitVal b k pi u) : Int)) +
        (p : Int) * (1 + (i : Int)) := by
  have hVY := upperVY_of_pattern b k pi e hpat
  have h := varLane_prefix (b ^ k) (szF b k M c s) (digitVal b k pi) (Wv b k pi e)
    (fun v _ => szF_pos b k M c s v hM) hVY.1 u i p hu hi hp
  rw [Qp_eq] at h
  rw [h]
  have hP := Pblk_eq b k M c s pi e hpat hM u (by omega)
  have hO := offs_szF b k M c s (digitVal b k pi u)
  push_cast
  rw [hP, hO]
  push_cast
  grind

/-- Every position `t < n` is (block `u`, pair `i`, parity `p`). -/
theorem exists_block_pos (g : Nat → Nat) : ∀ B m, m < offs g B → ∃ u, u < B ∧ offs g u ≤ m ∧ m < offs g u + g u
  | 0, m, h => by simp [offs] at h
  | B + 1, m, h => by
    by_cases hm : m < offs g B
    · obtain ⟨u, hu, h1, h2⟩ := exists_block_pos g B m hm
      exact ⟨u, by omega, h1, h2⟩
    · simp only [offs] at h
      exact ⟨B, by omega, by omega, h⟩

theorem position_decomp (b k M c s : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (hs : s ≤ b ^ k)
    (t : Nat) (ht : t < 2 * (M * b ^ k + c * s)) :
    ∃ u i p, u < b ^ k ∧ i < szF b k M c s (digitVal b k pi u) ∧ p ≤ 1 ∧
      t = 2 * (M * u + c * Xcnt b k pi s u + i) + p := by
  have hQB : offs (fun t => szF b k M c s (digitVal b k pi t)) (b ^ k) = M * b ^ k + c * s := by
    rw [Qp_eq, Xcnt_top b k s pi e hpat hs]
  obtain ⟨u, hu, h1, h2⟩ := exists_block_pos (fun t => szF b k M c s (digitVal b k pi t)) (b ^ k) (t / 2)
    (by rw [hQB]; omega)
  rw [Qp_eq] at h1 h2
  exact ⟨u, t / 2 - (M * u + c * Xcnt b k pi s u), t % 2, hu, by omega, by omega, by omega⟩

/-! ## 6. Planar points and the count -/

theorem sumVec_fst (b : Nat) (hb : 2 ≤ b) (f : Nat → Nat → Int × Int)
    (hf : ∀ d0 d1, (f d0 d1).1 = (d1 : Int) - (d0 : Int)) :
    ∀ k a c, a < b ^ k → c < b ^ k → (sumVec b (digitPairs b f k a c)).1 = (c : Int) - (a : Int)
  | 0, a, c, ha, hc => by
    simp only [Nat.pow_zero] at ha hc
    have ha0 : a = 0 := by omega
    have hc0 : c = 0 := by omega
    subst ha0; subst hc0; simp [digitPairs, sumVec]
  | k + 1, a, c, ha, hc => by
    have ha' : a / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by rw [Nat.pow_succ] at ha; exact ha)
    have hc' : c / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by rw [Nat.pow_succ] at hc; exact hc)
    have ih := sumVec_fst b hb f hf k (a / b) (c / b) ha' hc'
    simp only [digitPairs, sumVec]
    rw [ih, hf]
    have ha_eq : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hc_eq : b * (c / b) + c % b = c := Nat.div_add_mod c b
    have ha_int : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by exact_mod_cast ha_eq
    have hc_int : (b : Int) * ((c / b : Nat) : Int) + ((c % b : Nat) : Int) = (c : Int) := by exact_mod_cast hc_eq
    rw [Int.mul_sub]
    omega

theorem digitPairs_length (b : Nat) (f : Nat → Nat → Int × Int) : ∀ m a c, (digitPairs b f m a c).length = m
  | 0, _, _ => by simp [digitPairs]
  | m + 1, a, c => by simp [digitPairs, digitPairs_length b f m]

theorem digitPairs_all (b : Nat) (hb : 2 ≤ b) (f : Nat → Nat → Int × Int) (D : List (Int × Int))
    (hcov : ∀ d0 d1, d0 < b → d1 < b → f d0 d1 ∈ D) :
    ∀ m a c p, p ∈ digitPairs b f m a c → p ∈ D
  | 0, _, _, _, h => by simp [digitPairs] at h
  | m + 1, a, c, p, h => by
    simp only [digitPairs, List.mem_cons] at h
    rcases h with rfl | htail
    · exact hcov _ _ (Nat.mod_lt a (by omega)) (Nat.mod_lt c (by omega))
    · exact digitPairs_all b hb f D hcov m _ _ p htail

/-- The planar point of a pair of positions lies in the box of the expansion. -/
theorem planar_mem_box (b k : Nat) (hb : 2 ≤ b) (f : Nat → Nat → Int × Int) (D : List (Int × Int))
    (hcov : ∀ d0 d1, d0 < b → d1 < b → f d0 d1 ∈ D) (L : Nat)
    (hsupp : SuppMargin (expandP b D k) (-(L : Int)) (2 * L) 1) (a c : Nat) :
    sumVec b (digitPairs b f k a c) ∈ boxPoints (expandP b D k) (-(L : Int)) (2 * L) (2 * L) := by
  have hex := sumVec_mem_expandP b (by omega) D (digitPairs b f k a c) (digitPairs_all b hb f D hcov k a c)
  rw [digitPairs_length] at hex
  have hs' := hsupp _ _ hex
  exact (mem_boxPoints _ _ _ _ _).mpr ⟨by omega, by omega, by omega, by omega, hex⟩

theorem ev_FF (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k) (pi e : Nat → Nat) (d0 d1 : Nat) :
    evalPair ((2 * b ^ k : Nat) : Int) (ffDigit b pi e d0 d1) = (wF b k pi e d1 : Int) - (wF b k pi e d0 : Int) := by
  change evalPair ((2 * b ^ k : Nat) : Int) (shear b (ffPair pi e d0 d1)) = _
  rw [evalPair_shear b k hb hk]
  simp only [evalPair, ffPair, wF, Int.natCast_add, Int.natCast_mul]
  rw [Int.sub_mul]; omega

theorem ev_GG (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k) (pi e : Nat → Nat) (d0 d1 : Nat) :
    evalPair ((2 * b ^ k : Nat) : Int) (ggDigit b pi e d0 d1) = (wG b k pi e d1 : Int) - (wG b k pi e d0 : Int) := by
  change evalPair ((2 * b ^ k : Nat) : Int) (shear b (ggPair pi e d0 d1)) = _
  rw [evalPair_shear b k hb hk]
  simp only [evalPair, ggPair, wG, wF, Int.natCast_add, Int.natCast_mul]
  rw [Int.sub_mul]; omega

theorem ev_GF (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k) (pi e : Nat → Nat) (d0 d1 : Nat) :
    evalPair ((2 * b ^ k : Nat) : Int) (gfDigit b pi e d0 d1) = (wG b k pi e d1 : Int) - (wF b k pi e d0 : Int) := by
  change evalPair ((2 * b ^ k : Nat) : Int) (shear b (gfPair pi e d0 d1)) = _
  rw [evalPair_shear b k hb hk]
  simp only [evalPair, gfPair, wG, wF, Int.natCast_add, Int.natCast_mul]
  rw [Int.sub_mul]; omega

/-- The integer window: `|B·y − x| ≤ B·C` puts `y − ⌊x/B⌋` in `[−C, C]`. -/
theorem floor_window (B x y C : Int) (hB : 0 < B) (h1 : -(B * C) ≤ B * y - x) (h2 : B * y - x ≤ B * C) :
    -C ≤ y - x / B ∧ y - x / B ≤ C := by
  have hq := Int.mul_ediv_add_emod x B
  have hr0 := Int.emod_nonneg x (by omega : B ≠ 0)
  have hr1 := Int.emod_lt_of_pos x hB
  constructor
  · have hl : B * (-C) ≤ B * (y - x / B) := by rw [Int.mul_neg, Int.mul_sub]; omega
    exact Int.le_of_mul_le_mul_left hl hB
  · have hl : B * (y - x / B) < B * (C + 1) := by rw [Int.mul_add, Int.mul_one, Int.mul_sub]; omega
    have := Int.lt_of_mul_lt_mul_left hl (by omega)
    omega

/-- The offsets `−C, …, C`. -/
def offL (C : Nat) : List Int := (List.range (2 * C + 1)).map (fun (j : Nat) => (j : Int) - (C : Int))

theorem mem_offL (C : Nat) (x : Int) (h1 : -(C : Int) ≤ x) (h2 : x ≤ (C : Int)) : x ∈ offL C := by
  simp only [offL, List.mem_map, List.mem_range]
  exact ⟨(x + C).toNat, by omega, by omega⟩

theorem length_offL (C : Nat) : (offL C).length = 2 * C + 1 := by simp [offL]

/-- The value of a run read as `A0·v + B0`, from its planar point `z` (oriented by `sg`), its two pair indices
    and the two remainders `a` (extended blocks) and `cc` (value offsets). -/
def runVal (b k M c s A0 B0 p1 p2 : Nat) (sg : Int) (z : Int × Int) (a cc : Int) (i1 i2 : Nat) : Nat :=
  let B : Int := ((b ^ k : Nat) : Int)
  let n : Int := 2 * ((M : Int) * B + (c : Int) * (s : Int))
  let du : Int := sg * z.1
  let dG : Int := sg * evalPair ((2 * b ^ k : Nat) : Int) z - 2 * B * du
  let dX : Int := ((s : Int) * du) / B + a
  let dT : Int := ((s : Int) * dG) / B + cc
  let pos : Int := (M : Int) * du + (c : Int) * dX + (i2 : Int) - (i1 : Int)
  let S : Int := n * pos + (M : Int) * dG + (c : Int) * dT + (p2 : Int) * (1 + (i2 : Int)) - (p1 : Int) * (1 + (i1 : Int))
  let L : Int := 2 * pos + (p2 : Int) - (p1 : Int)
  ((A0 : Int) * S + (B0 : Int) * L).natAbs

def CXk (b k : Nat) : Nat := 4 * k * b
def CTk (b k : Nat) : Nat := 4 * k * (k + 1) * b * b + 4 * k * b

/-- The candidates of one kind of run (one parity pair and orientation). -/
def covKind (b k M c s A0 B0 p1 p2 : Nat) (sg : Int) (pts : List (Int × Int)) : List Nat :=
  pts.flatMap (fun z => (offL (CXk b k)).flatMap (fun a => (offL (CTk b k)).flatMap (fun cc =>
    (List.range (M + c)).flatMap (fun i1 => (List.range (M + c)).map (fun i2 =>
      runVal b k M c s A0 B0 p1 p2 sg z a cc i1 i2)))))

theorem length_flatMap_const {α β : Type} (f : α → List β) (m : Nat) (hf : ∀ x, (f x).length = m) :
    ∀ l : List α, (l.flatMap f).length = l.length * m
  | [] => by simp
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hf x, length_flatMap_const f m hf l, List.length_cons, Nat.succ_mul]
    omega

theorem length_covKind (b k M c s A0 B0 p1 p2 : Nat) (sg : Int) (pts : List (Int × Int)) :
    (covKind b k M c s A0 B0 p1 p2 sg pts).length =
      pts.length * ((2 * CXk b k + 1) * ((2 * CTk b k + 1) * ((M + c) * (M + c)))) := by
  unfold covKind
  have h4 : ∀ z a cc i1, ((List.range (M + c)).map (fun i2 =>
      runVal b k M c s A0 B0 p1 p2 sg z a cc i1 i2)).length = M + c := by intros; simp
  have h3 : ∀ z a cc, ((List.range (M + c)).flatMap (fun i1 => (List.range (M + c)).map (fun i2 =>
      runVal b k M c s A0 B0 p1 p2 sg z a cc i1 i2))).length = (M + c) * (M + c) := by
    intro z a cc; rw [length_flatMap_const _ (M + c) (h4 z a cc), List.length_range]
  have h2 : ∀ z a, ((offL (CTk b k)).flatMap (fun cc => (List.range (M + c)).flatMap (fun i1 =>
      (List.range (M + c)).map (fun i2 => runVal b k M c s A0 B0 p1 p2 sg z a cc i1 i2)))).length =
      (2 * CTk b k + 1) * ((M + c) * (M + c)) := by
    intro z a; rw [length_flatMap_const _ _ (h3 z a), length_offL]
  have h1 : ∀ z, ((offL (CXk b k)).flatMap (fun a => (offL (CTk b k)).flatMap (fun cc =>
      (List.range (M + c)).flatMap (fun i1 => (List.range (M + c)).map (fun i2 =>
        runVal b k M c s A0 B0 p1 p2 sg z a cc i1 i2))))).length =
      (2 * CXk b k + 1) * ((2 * CTk b k + 1) * ((M + c) * (M + c))) := by
    intro z; rw [length_flatMap_const _ _ (h2 z), length_offL]
  exact length_flatMap_const _ _ h1 pts

/-- `Φ_p(u)`: the even (`p = 0`) or odd (`p = 1`) prefix sum of `minDigitSeq` at `u`, without its constant. -/
def Phi (b k : Nat) (pi e : Nat → Nat) (p u : Nat) : Int :=
  (digitSum b (wF b k pi e) k u : Int) + (p : Int) * (digitVal b k pi u : Int)

theorem bound_scale (b k : Nat) : ((2 * k * b ^ (k + 1) : Nat) : Int) = ((b ^ k : Nat) : Int) * ((2 * k * b : Nat) : Int) := by
  rw [Nat.pow_succ]; push_cast; grind

theorem bound_scale2 (b k : Nat) :
    ((2 * k * (k + 1) * b ^ (k + 2) : Nat) : Int) = ((b ^ k : Nat) : Int) * ((2 * k * (k + 1) * b * b : Nat) : Int) := by
  rw [show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ]; push_cast; grind

/-- **The cover.** A run from (block `u1`, pair `i1`, parity `p1`) to (block `u2`, pair `i2`, parity `p2`) whose
    planar point is `z` (oriented by `sg`) has its value, in the reading `A0·v + B0`, among `covKind`. -/
theorem run_mem_cover (b k M c s A0 B0 : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (hM : 1 ≤ M)
    (hs : s < b ^ k) (u1 i1 p1 u2 i2 p2 : Nat) (hu1 : u1 < b ^ k) (hu2 : u2 < b ^ k)
    (hi1 : i1 < szF b k M c s (digitVal b k pi u1)) (hi2 : i2 < szF b k M c s (digitVal b k pi u2))
    (hp1 : p1 ≤ 1) (hp2 : p2 ≤ 1)
    (sg : Int) (z : Int × Int) (pts : List (Int × Int)) (hz : z ∈ pts)
    (hz1 : sg * z.1 = (u2 : Int) - (u1 : Int))
    (hzev : sg * evalPair ((2 * b ^ k : Nat) : Int) z = Phi b k pi e p2 u2 - Phi b k pi e p1 u1)
    (val : Nat)
    (hval : (val : Int) =
      (A0 : Int) * ((rangeSum (varLaneSeq (b ^ k) (szF b k M c s) (digitVal b k pi) (Wv b k pi e)) 0
          (2 * (M * u2 + c * Xcnt b k pi s u2 + i2) + p2) : Int) -
        (rangeSum (varLaneSeq (b ^ k) (szF b k M c s) (digitVal b k pi) (Wv b k pi e)) 0
          (2 * (M * u1 + c * Xcnt b k pi s u1 + i1) + p1) : Int)) +
      (B0 : Int) * (((2 * (M * u2 + c * Xcnt b k pi s u2 + i2) + p2 : Nat) : Int) -
        ((2 * (M * u1 + c * Xcnt b k pi s u1 + i1) + p1 : Nat) : Int))) :
    val ∈ covKind b k M c s A0 B0 p1 p2 sg pts := by
  have hb : 2 ≤ b := hpat.1
  have hVY := upperVY_of_pattern b k pi e hpat
  have hBpos : (0 : Int) < ((b ^ k : Nat) : Int) := by have := Nat.one_le_pow k b (by omega); omega
  have hP1 := design_prefix b k M c s pi e hpat hM u1 i1 p1 hu1 hi1 hp1
  have hP2 := design_prefix b k M c s pi e hpat hM u2 i2 p2 hu2 hi2 hp2
  have hn := n_eq b k M c s (by omega) (by omega)
  -- the extended-blocks remainder
  have hX1 := XiX_bound b pi e hpat k s u1 hs (by omega)
  have hX2 := XiX_bound b pi e hpat k s u2 hs (by omega)
  rw [bound_scale b k] at hX1 hX2
  unfold XiX at hX1 hX2
  let ΔX : Int := (Xcnt b k pi s u2 : Int) - (Xcnt b k pi s u1 : Int)
  have hwX := floor_window ((b ^ k : Nat) : Int) ((s : Int) * ((u2 : Int) - (u1 : Int))) ΔX
    ((4 * k * b : Nat) : Int) hBpos
    (by simp only [ΔX]; rw [Int.mul_sub, Int.mul_sub]; push_cast at hX1 hX2 ⊢; grind)
    (by simp only [ΔX]; rw [Int.mul_sub, Int.mul_sub]; push_cast at hX1 hX2 ⊢; grind)
  -- the value-offset remainder
  have hH1 := Hsum_bound b pi e hpat k s u1 hs (by omega)
  have hH2 := Hsum_bound b pi e hpat k s u2 hs (by omega)
  rw [bound_scale2 b k] at hH1 hH2
  have hD1 := DeltaE_bound b hb k s (digitVal b k pi u1) hs (by have := hVY.1 u1 hu1; omega)
  have hD2 := DeltaE_bound b hb k s (digitVal b k pi u2) hs (by have := hVY.1 u2 hu2; omega)
  rw [bound_scale b k] at hD1 hD2
  unfold DeltaE at hD1 hD2
  have hRH1 := Rsum_Hsum b k s pi e u1
  have hRH2 := Rsum_Hsum b k s pi e u2
  have hG1 := Gsum_eq b k pi e hpat u1 hu1
  have hG2 := Gsum_eq b k pi e hpat u2 hu2
  let ΔG : Int := (Gsum b k pi e u2 + (p2 : Int) * (digitVal b k pi u2 : Int)) -
    (Gsum b k pi e u1 + (p1 : Int) * (digitVal b k pi u1 : Int))
  let ΔT : Int := (Rsum b k pi e s u2 + (p2 : Int) * (Ecnt b k s (digitVal b k pi u2) : Int)) -
    (Rsum b k pi e s u1 + (p1 : Int) * (Ecnt b k s (digitVal b k pi u1) : Int))
  have hpT : ∀ (p : Nat) (x : Int) (C : Int), p ≤ 1 → -C ≤ x → x ≤ C → -C ≤ (p : Int) * x ∧ (p : Int) * x ≤ C ∧ 0 ≤ C := by
    intro p x C hp h1 h2
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp <;> omega
  have hq1 := hpT p1 (((b ^ k : Nat) : Int) * (Ecnt b k s (digitVal b k pi u1) : Int) - (s : Int) * (digitVal b k pi u1 : Int))
    _ hp1 hD1.1 hD1.2
  have hq2 := hpT p2 (((b ^ k : Nat) : Int) * (Ecnt b k s (digitVal b k pi u2) : Int) - (s : Int) * (digitVal b k pi u2 : Int))
    _ hp2 hD2.1 hD2.2
  have hwT := floor_window ((b ^ k : Nat) : Int) ((s : Int) * ΔG) ΔT ((CTk b k : Nat) : Int) hBpos
    (by
      simp only [ΔG, ΔT, CTk]
      have e1 : ((b ^ k : Nat) : Int) * (((4 * k * (k + 1) * b * b + 4 * k * b : Nat) : Int)) =
          2 * (((b ^ k : Nat) : Int) * ((2 * k * (k + 1) * b * b : Nat) : Int)) +
          2 * (((b ^ k : Nat) : Int) * ((2 * k * b : Nat) : Int)) := by push_cast; grind
      rw [e1]
      have e2 : ((b ^ k : Nat) : Int) * ((Rsum b k pi e s u2 + (p2 : Int) * (Ecnt b k s (digitVal b k pi u2) : Int)) -
          (Rsum b k pi e s u1 + (p1 : Int) * (Ecnt b k s (digitVal b k pi u1) : Int))) -
          (s : Int) * ((Gsum b k pi e u2 + (p2 : Int) * (digitVal b k pi u2 : Int)) -
          (Gsum b k pi e u1 + (p1 : Int) * (digitVal b k pi u1 : Int))) =
          (Hsum b k pi e s u2 + (p2 : Int) * (((b ^ k : Nat) : Int) * (Ecnt b k s (digitVal b k pi u2) : Int) -
            (s : Int) * (digitVal b k pi u2 : Int))) -
          (Hsum b k pi e s u1 + (p1 : Int) * (((b ^ k : Nat) : Int) * (Ecnt b k s (digitVal b k pi u1) : Int) -
            (s : Int) * (digitVal b k pi u1 : Int))) := by
        rw [← hRH1, ← hRH2]; grind
      rw [e2]; omega)
    (by
      simp only [ΔG, ΔT, CTk]
      have e1 : ((b ^ k : Nat) : Int) * (((4 * k * (k + 1) * b * b + 4 * k * b : Nat) : Int)) =
          2 * (((b ^ k : Nat) : Int) * ((2 * k * (k + 1) * b * b : Nat) : Int)) +
          2 * (((b ^ k : Nat) : Int) * ((2 * k * b : Nat) : Int)) := by push_cast; grind
      rw [e1]
      have e2 : ((b ^ k : Nat) : Int) * ((Rsum b k pi e s u2 + (p2 : Int) * (Ecnt b k s (digitVal b k pi u2) : Int)) -
          (Rsum b k pi e s u1 + (p1 : Int) * (Ecnt b k s (digitVal b k pi u1) : Int))) -
          (s : Int) * ((Gsum b k pi e u2 + (p2 : Int) * (digitVal b k pi u2 : Int)) -
          (Gsum b k pi e u1 + (p1 : Int) * (digitVal b k pi u1 : Int))) =
          (Hsum b k pi e s u2 + (p2 : Int) * (((b ^ k : Nat) : Int) * (Ecnt b k s (digitVal b k pi u2) : Int) -
            (s : Int) * (digitVal b k pi u2 : Int))) -
          (Hsum b k pi e s u1 + (p1 : Int) * (((b ^ k : Nat) : Int) * (Ecnt b k s (digitVal b k pi u1) : Int) -
            (s : Int) * (digitVal b k pi u1 : Int))) := by
        rw [← hRH1, ← hRH2]; grind
      rw [e2]; omega)
  -- the planar point gives `Δu` and `ΔG`
  have hdG : sg * evalPair ((2 * b ^ k : Nat) : Int) z - 2 * ((b ^ k : Nat) : Int) * (sg * z.1) = ΔG := by
    rw [hzev, hz1]; simp only [ΔG, Phi]; rw [hG1, hG2]; push_cast; grind
  -- membership
  unfold covKind
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨z, hz, ΔX - ((s : Int) * ((u2 : Int) - (u1 : Int))) / ((b ^ k : Nat) : Int),
    mem_offL _ _ (by have := hwX.1; push_cast at this ⊢; unfold CXk; push_cast; omega)
      (by have := hwX.2; push_cast at this ⊢; unfold CXk; push_cast; omega),
    ΔT - ((s : Int) * ΔG) / ((b ^ k : Nat) : Int), mem_offL _ _ hwT.1 hwT.2,
    i1, by have := szF_le b k M c s (digitVal b k pi u1); omega,
    i2, by have := szF_le b k M c s (digitVal b k pi u2); omega, ?_⟩
  unfold runVal
  simp only []
  rw [hdG, hz1]
  have hnI : ((2 * offs (szF b k M c s) (b ^ k) : Nat) : Int) = 2 * ((M : Int) * ((b ^ k : Nat) : Int) + (c : Int) * (s : Int)) := by
    rw [hn]; push_cast; omega
  rw [hP1, hP2, hnI] at hval
  have hfin : (A0 : Int) * (2 * ((M : Int) * ((b ^ k : Nat) : Int) + (c : Int) * (s : Int)) *
      ((M : Int) * ((u2 : Int) - (u1 : Int)) +
        (c : Int) * ((s : Int) * ((u2 : Int) - (u1 : Int)) / ((b ^ k : Nat) : Int) +
          (ΔX - (s : Int) * ((u2 : Int) - (u1 : Int)) / ((b ^ k : Nat) : Int))) + (i2 : Int) - (i1 : Int)) +
      (M : Int) * ΔG + (c : Int) * ((s : Int) * ΔG / ((b ^ k : Nat) : Int) + (ΔT - (s : Int) * ΔG / ((b ^ k : Nat) : Int))) +
      (p2 : Int) * (1 + (i2 : Int)) - (p1 : Int) * (1 + (i1 : Int))) +
      (B0 : Int) * (2 * ((M : Int) * ((u2 : Int) - (u1 : Int)) +
        (c : Int) * ((s : Int) * ((u2 : Int) - (u1 : Int)) / ((b ^ k : Nat) : Int) +
          (ΔX - (s : Int) * ((u2 : Int) - (u1 : Int)) / ((b ^ k : Nat) : Int))) + (i2 : Int) - (i1 : Int)) +
        (p2 : Int) - (p1 : Int)) = (val : Int) := by
    rw [hval]; simp only [ΔX, ΔG, ΔT]; push_cast; grind
  rw [hfin]; simp

theorem rangeSum_affine' (A0 B0 : Nat) (v : Nat → Nat) :
    ∀ t, rangeSum (fun i => A0 * v i + B0) 0 t = A0 * rangeSum v 0 t + B0 * t
  | 0 => by simp [rangeSum]
  | t + 1 => by
    simp only [rangeSum, Nat.zero_add, rangeSum_affine' A0 B0 v t, Nat.mul_add, Nat.mul_one]
    omega

theorem planar_eval (b k : Nat) (hb : 2 ≤ b) (W0 W1 : Nat → Nat) (f : Nat → Nat → Int × Int)
    (hev : ∀ d0 d1, d0 < b → d1 < b → evalPair ((2 * b ^ k : Nat) : Int) (f d0 d1) = (W1 d1 : Int) - (W0 d0 : Int))
    (a c : Nat) :
    evalPair ((2 * b ^ k : Nat) : Int) (sumVec b (digitPairs b f k a c)) =
      (digitSum b W1 k c : Int) - (digitSum b W0 k a : Int) := by
  rw [evalPair_sumVec, evalTuple_digitPairs b W0 W1 f _ hev hb k a c]

theorem boxPoints_length (X : Int → Int → Bool) (lo : Int) (w : Nat) :
    (boxPoints X lo w w).length = (cntPat X [(0, 0)] lo w).toNat := by
  have := length_boxPoints_eq_cntPat X lo w
  omega

/-- **METH-114, proved (`digitRev_design_planar_bound`).** For every base `b ≥ 2`, level `k ≥ 1`, lowest size
    `M ≥ 1`, extension step `c`, `s < b^k`, valid pattern `(π, e)`, digit sets covering `ffDigit`, `ggDigit`,
    `gfDigit` with supporting boxes, and every affine reading `A0·v + B0`: the lane design with unequal blocks
    (digit-reversed choice, size n = 2(M·b^k + c·s)) has
      S ≤ (|P_k(D_FF)| + |P_k(D_GG)| + 2·|P_k(D_GF)|)·(2CX + 1)(2CT + 1)(M + c)² + n,
    CX = 4k·b, CT = 4k(k+1)·b² + 4k·b: the planar counts of the uniform design times a polynomial in k. -/
theorem digitRev_design_planar_bound (b k M c s A0 B0 : Nat) (hk : 1 ≤ k) (hM : 1 ≤ M) (hs : s < b ^ k)
    (pi e : Nat → Nat) (hpat : ValidPattern b pi e)
    (D_FF D_GG D_GF : List (Int × Int))
    (hFF_cov : ∀ d0 d1, d0 < b → d1 < b → ffDigit b pi e d0 d1 ∈ D_FF)
    (hGG_cov : ∀ d0 d1, d0 < b → d1 < b → ggDigit b pi e d0 d1 ∈ D_GG)
    (hGF_cov : ∀ d0 d1, d0 < b → d1 < b → gfDigit b pi e d0 d1 ∈ D_GF)
    (L_F L_G L_GF : Nat)
    (hsupp_F : SuppMargin (expandP b D_FF k) (-(L_F : Int)) (2 * L_F) 1)
    (hsupp_G : SuppMargin (expandP b D_GG k) (-(L_G : Int)) (2 * L_G) 1)
    (hsupp_GF : SuppMargin (expandP b D_GF k) (-(L_GF : Int)) (2 * L_GF) 1) :
    distinctSumCount (2 * (M * b ^ k + c * s))
        (fun t => A0 * varLaneSeq (b ^ k) (szF b k M c s) (digitVal b k pi) (Wv b k pi e) t + B0) ≤
      ((cntPat (expandP b D_FF k) [(0, 0)] (-(L_F : Int)) (2 * L_F)).toNat +
        (cntPat (expandP b D_GG k) [(0, 0)] (-(L_G : Int)) (2 * L_G)).toNat +
        2 * (cntPat (expandP b D_GF k) [(0, 0)] (-(L_GF : Int)) (2 * L_GF)).toNat) *
        ((2 * CXk b k + 1) * ((2 * CTk b k + 1) * ((M + c) * (M + c)))) +
      2 * (M * b ^ k + c * s) := by
  have hb : 2 ≤ b := hpat.1
  let base := varLaneSeq (b ^ k) (szF b k M c s) (digitVal b k pi) (Wv b k pi e)
  let seq : Nat → Nat := fun t => A0 * base t + B0
  let n := 2 * (M * b ^ k + c * s)
  let ptsFF := boxPoints (expandP b D_FF k) (-(L_F : Int)) (2 * L_F) (2 * L_F)
  let ptsGG := boxPoints (expandP b D_GG k) (-(L_G : Int)) (2 * L_G) (2 * L_G)
  let ptsGF := boxPoints (expandP b D_GF k) (-(L_GF : Int)) (2 * L_GF) (2 * L_GF)
  let covT : List Nat := (List.range n).map (fun u => rangeSum seq 0 n - rangeSum seq 0 u)
  let cover : List Nat := covKind b k M c s A0 B0 0 0 1 ptsFF ++ covKind b k M c s A0 B0 1 1 1 ptsGG ++
    covKind b k M c s A0 B0 0 1 1 ptsGF ++ covKind b k M c s A0 B0 1 0 (-1) ptsGF ++ covT
  have hf_FF : ∀ d0 d1, (ffDigit b pi e d0 d1).1 = (d1 : Int) - (d0 : Int) := by
    intro d0 d1; simp [ffDigit, shear, ffPair]
  have hf_GG : ∀ d0 d1, (ggDigit b pi e d0 d1).1 = (d1 : Int) - (d0 : Int) := by
    intro d0 d1; simp [ggDigit, shear, ggPair]
  have hf_GF : ∀ d0 d1, (gfDigit b pi e d0 d1).1 = (d1 : Int) - (d0 : Int) := by
    intro d0 d1; simp [gfDigit, shear, gfPair]
  have hsub : ∀ x ∈ (allConsecSums n seq).eraseDups, x ∈ cover := by
    intro x hx
    obtain ⟨t1, len, ht1, hlen, rfl⟩ := mem_all n seq x (List.mem_eraseDups.mp hx)
    have hseg := seg_eq seq t1 len
    by_cases hend : t1 + (len + 1) = n
    · have hmem : segSum seq t1 (t1 + len) ∈ covT := by
        simp only [covT, List.mem_map, List.mem_range]
        exact ⟨t1, ht1, by rw [hend] at hseg; omega⟩
      simp only [cover, List.mem_append]; exact Or.inr hmem
    · have ht2 : t1 + (len + 1) < n := by omega
      obtain ⟨u1, i1, p1, hu1, hi1, hp1, ht1e⟩ := position_decomp b k M c s pi e hpat (by omega) t1 ht1
      obtain ⟨u2, i2, p2, hu2, hi2, hp2, ht2e⟩ := position_decomp b k M c s pi e hpat (by omega) _ ht2
      have hgen : (segSum seq t1 (t1 + len) : Int) =
          (A0 : Int) * ((rangeSum base 0 (t1 + (len + 1)) : Int) - (rangeSum base 0 t1 : Int)) +
          (B0 : Int) * (((t1 + (len + 1) : Nat) : Int) - (t1 : Int)) := by
        have h1 := rangeSum_affine' A0 B0 base t1
        have h2 := rangeSum_affine' A0 B0 base (t1 + (len + 1))
        have hseg' : (rangeSum seq 0 (t1 + (len + 1)) : Int) = (rangeSum seq 0 t1 : Int) + (segSum seq t1 (t1 + len) : Int) := by
          exact_mod_cast hseg
        have h1' : (rangeSum seq 0 t1 : Int) = (A0 : Int) * (rangeSum base 0 t1 : Int) + (B0 : Int) * (t1 : Int) := by
          exact_mod_cast h1
        have h2' : (rangeSum seq 0 (t1 + (len + 1)) : Int) =
            (A0 : Int) * (rangeSum base 0 (t1 + (len + 1)) : Int) + (B0 : Int) * ((t1 + (len + 1) : Nat) : Int) := by
          exact_mod_cast h2
        rw [Int.mul_sub, Int.mul_sub]; omega
      generalize segSum seq t1 (t1 + len) = val at hgen ⊢
      rw [ht2e] at hgen; rw [ht1e] at hgen
      rcases (by omega : p1 = 0 ∨ p1 = 1) with hp1' | hp1' <;>
        rcases (by omega : p2 = 0 ∨ p2 = 1) with hp2' | hp2' <;> subst hp1' <;> subst hp2'
      · -- even → even
        have hm := run_mem_cover b k M c s A0 B0 pi e hpat hM hs u1 i1 0 u2 i2 0 hu1 hu2 hi1 hi2 (by omega) (by omega)
          1 (sumVec b (digitPairs b (ffDigit b pi e) k u1 u2)) ptsFF
          (planar_mem_box b k hb _ D_FF hFF_cov L_F hsupp_F u1 u2)
          (by rw [Int.one_mul, sumVec_fst b hb _ hf_FF k u1 u2 hu1 hu2])
          (by rw [Int.one_mul, planar_eval b k hb _ _ _ (fun d0 d1 _ _ => ev_FF b k hb hk pi e d0 d1)]; simp [Phi])
          _ hgen
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
      · -- even → odd
        have hm := run_mem_cover b k M c s A0 B0 pi e hpat hM hs u1 i1 0 u2 i2 1 hu1 hu2 hi1 hi2 (by omega) (by omega)
          1 (sumVec b (digitPairs b (gfDigit b pi e) k u1 u2)) ptsGF
          (planar_mem_box b k hb _ D_GF hGF_cov L_GF hsupp_GF u1 u2)
          (by rw [Int.one_mul, sumVec_fst b hb _ hf_GF k u1 u2 hu1 hu2])
          (by
            rw [Int.one_mul, planar_eval b k hb _ _ _ (fun d0 d1 _ _ => ev_GF b k hb hk pi e d0 d1),
              wG_eq b k pi e hpat u2 hu2]
            simp [Phi])
          _ hgen
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inr hm))
      · -- odd → even (the GF point of the reversed pair, negated)
        have hm := run_mem_cover b k M c s A0 B0 pi e hpat hM hs u1 i1 1 u2 i2 0 hu1 hu2 hi1 hi2 (by omega) (by omega)
          (-1) (sumVec b (digitPairs b (gfDigit b pi e) k u2 u1)) ptsGF
          (planar_mem_box b k hb _ D_GF hGF_cov L_GF hsupp_GF u2 u1)
          (by rw [sumVec_fst b hb _ hf_GF k u2 u1 hu2 hu1]; omega)
          (by
            rw [planar_eval b k hb _ _ _ (fun d0 d1 _ _ => ev_GF b k hb hk pi e d0 d1),
              wG_eq b k pi e hpat u1 hu1]
            simp [Phi]; push_cast; omega)
          _ hgen
        simp only [cover, List.mem_append]; exact Or.inl (Or.inr hm)
      · -- odd → odd
        have hm := run_mem_cover b k M c s A0 B0 pi e hpat hM hs u1 i1 1 u2 i2 1 hu1 hu2 hi1 hi2 (by omega) (by omega)
          1 (sumVec b (digitPairs b (ggDigit b pi e) k u1 u2)) ptsGG
          (planar_mem_box b k hb _ D_GG hGG_cov L_G hsupp_G u1 u2)
          (by rw [Int.one_mul, sumVec_fst b hb _ hf_GG k u1 u2 hu1 hu2])
          (by
            rw [Int.one_mul, planar_eval b k hb _ _ _ (fun d0 d1 _ _ => ev_GG b k hb hk pi e d0 d1),
              wG_eq b k pi e hpat u2 hu2, wG_eq b k pi e hpat u1 hu1]
            simp [Phi])
          _ hgen
        simp only [cover, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
  have hle := length_le_of_nodup_subset (nodup_eraseDups _) hsub
  have hcl : cover.length =
      ptsFF.length * ((2 * CXk b k + 1) * ((2 * CTk b k + 1) * ((M + c) * (M + c)))) +
      ptsGG.length * ((2 * CXk b k + 1) * ((2 * CTk b k + 1) * ((M + c) * (M + c)))) +
      ptsGF.length * ((2 * CXk b k + 1) * ((2 * CTk b k + 1) * ((M + c) * (M + c)))) +
      ptsGF.length * ((2 * CXk b k + 1) * ((2 * CTk b k + 1) * ((M + c) * (M + c)))) + n := by
    simp only [cover, List.length_append, length_covKind, covT, List.length_map, List.length_range]
  have hF := boxPoints_length (expandP b D_FF k) (-(L_F : Int)) (2 * L_F)
  have hG := boxPoints_length (expandP b D_GG k) (-(L_G : Int)) (2 * L_G)
  have hGF := boxPoints_length (expandP b D_GF k) (-(L_GF : Int)) (2 * L_GF)
  unfold distinctSumCount
  calc (allConsecSums n seq).eraseDups.length ≤ cover.length := hle
    _ = _ := hcl
    _ = _ := by
      simp only [ptsFF, ptsGG, ptsGF]
      rw [hF, hG, hGF]
      generalize (2 * CXk b k + 1) * ((2 * CTk b k + 1) * ((M + c) * (M + c))) = K
      generalize (cntPat (expandP b D_FF k) [(0, 0)] (-(L_F : Int)) (2 * L_F)).toNat = NF
      generalize (cntPat (expandP b D_GG k) [(0, 0)] (-(L_G : Int)) (2 * L_G)).toNat = NG
      generalize (cntPat (expandP b D_GF k) [(0, 0)] (-(L_GF : Int)) (2 * L_GF)).toNat = NGF
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
      omega

/-! ## 7. Base 12 (BND-36's certificate) at every size

The automaton data below is BND-36's base-12 certificate, copied verbatim from `DigitAutomatonBounds.lean`
(where it is private) and renamed `ov12c_…`; every property of it used here is rechecked by `decide`. -/

def ov12c_D_FF : List (Int × Int) := [(-11, -10), (-10, -10), (-10, -9), (-9, -10), (-9, -9), (-8, -10), (-8, -8), (-7, -10), (-7, -9), (-7, -7), (-7, 0), (-6, -10), (-6, -9), (-6, -8), (-6, 0), (-6, 1), (-5, -10), (-5, -9), (-5, -8), (-5, -1), (-5, 0), (-5, 1), (-4, -10), (-4, -8), (-4, 0), (-3, -10), (-3, -9), (-3, -7), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-2, -9), (-2, -8), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-1, -8), (-1, -1), (-1, 0), (-1, 1), (0, 0), (1, -1), (1, 0), (1, 1), (1, 8), (2, -1), (2, 0), (2, 1), (2, 2), (2, 8), (2, 9), (3, -1), (3, 0), (3, 1), (3, 2), (3, 7), (3, 9), (3, 10), (4, 0), (4, 8), (4, 10), (5, -1), (5, 0), (5, 1), (5, 8), (5, 9), (5, 10), (6, -1), (6, 0), (6, 8), (6, 9), (6, 10), (7, 0), (7, 7), (7, 9), (7, 10), (8, 8), (8, 10), (9, 9), (9, 10), (10, 9), (10, 10), (11, 10)]
def ov12c_tbl_FF : List (List (List (Int × Int))) := [
  [[(0, 0)], [], [], [], [], [], [], [], [], [], [], []],
  [[(0, 0)], [(0, 0)], [(-1, -1)], [], [], [], [], [], [(0, 0)], [], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [], [], [], [], [(0, 0)], [(0, 0)], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [], [], [], [(0, 0)], [], [(0, 0)], [(0, 0)], [(0, -1)]],
  [[(0, 0)], [], [(-1, -1)], [], [(-1, -1)], [], [], [], [(0, 0)], [], [(0, 0)], []],
  [[(-1, 0), (0, 0)], [(0, 0)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [], [], [(0, 0)], [(0, 0)], [(0, 0)], [(0, -1)]],
  [[(-1, 0), (0, 0)], [(-1, 0)], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [], [], [(0, 0)], [(0, 0)], [(0, 0)], [(0, -1)]],
  [[(-1, 0), (0, 0)], [(-1, 0)], [(-1, -1)], [(-1, -1)], [(-1, -1)], [], [], [(0, 0)], [], [(0, 0)], [(0, 0)], [(-1, -1)]],
  [[(-1, 0)], [], [(-1, -1)], [], [(-1, -1)], [], [], [], [(0, 0)], [], [(0, 0)], []],
  [[(-1, 0)], [(-1, 0)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [], [], [], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [(-1, -1)], [(-1, -1)], [], [], [], [], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [], [(-1, -1)], [], [], [], [], [], [(0, 0)], [(-1, -1)]]
]
def ov12c_st_FF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)], [(0, 0), (1, 0)], [(0, 0), (0, 1)]]
def ov12c_mat_FF : List (List Int) := [[85, -4, -3, 0], [52, 4, 0, 4], [56, -2, 0, 0], [40, 4, 0, 6]]
def ov12c_w_FF : List Int := [1000000, -51723, -37452, -2791]

def ov12c_D_GG : List (Int × Int) := [(-11, -6), (-10, -6), (-10, -5), (-9, -6), (-9, -5), (-8, -6), (-8, -4), (-7, -6), (-7, -5), (-7, -3), (-7, -2), (-6, -6), (-6, -5), (-6, -4), (-6, -2), (-6, -1), (-5, -5), (-5, -4), (-5, -2), (-5, -1), (-4, -4), (-4, -2), (-4, 0), (-3, -4), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 4), (5, 1), (5, 2), (5, 4), (5, 5), (6, 1), (6, 2), (6, 4), (6, 5), (6, 6), (7, 2), (7, 3), (7, 5), (7, 6), (8, 4), (8, 6), (9, 5), (9, 6), (10, 5), (10, 6), (11, 6)]
def ov12c_tbl_GG : List (List (List (Int × Int))) := [
  [[(0, 0)], [], [], [], [], [], [], [], [], [], [], []],
  [[(0, 0)], [(0, 0)], [(0, 0)], [], [], [], [(-1, -1)], [], [], [], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [], [(-1, -1)], [(-1, -1)], [], [], [], [(0, -1)]],
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [], [(-1, -1)], [(-1, -1)], [], [], [], [(0, -1)]],
  [[(0, 0)], [], [(0, 0)], [], [(0, 0)], [], [(-1, -1)], [], [(-1, -1)], [], [], []],
  [[], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)], []],
  [[], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [(-1, -1), (0, 0)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)]],
  [[], [], [(0, 0)], [(0, 0)], [], [(0, 0)], [(0, 0)], [(-1, -1)], [(-1, -1)], [], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [], [], [], [(0, 0)], [], [(0, 0)], [], [(-1, -1)], [], [(-1, -1)], []],
  [[(-1, 0)], [(-1, 0)], [], [], [], [(0, 0)], [(0, 0)], [], [(-1, -1)], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [], [], [(0, 0)], [(0, 0)], [], [], [(-1, -1)], [(-1, -1)], [(-1, -1)]],
  [[(-1, 0)], [(-1, 0)], [], [], [], [], [(0, 0)], [], [], [], [(-1, -1)], [(-1, -1)]]
]
def ov12c_st_GG : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)]]
def ov12c_mat_GG : List (List Int) := [[77, -1], [54, 0]]
def ov12c_w_GG : List Int := [1000000, -13107]

def ov12c_D_GF : List (Int × Int) := [(-11, -5), (-10, -5), (-9, -5), (-9, -4), (-8, -4), (-8, -3), (-7, -3), (-7, -1), (-7, 5), (-6, -2), (-6, -1), (-6, 5), (-5, -1), (-5, 0), (-5, 4), (-5, 5), (-5, 6), (-4, 0), (-4, 1), (-4, 4), (-4, 5), (-4, 6), (-4, 7), (-3, 1), (-3, 5), (-3, 7), (-3, 9), (-2, 1), (-2, 2), (-2, 5), (-2, 6), (-2, 9), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 7), (-1, 8), (-1, 9), (-1, 10), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 1), (1, 3), (1, 5), (1, 7), (1, 9), (1, 11), (2, 2), (2, 6), (2, 9), (2, 10), (2, 11), (3, 3), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 8), (4, 9), (4, 10), (4, 11), (5, 9), (5, 11), (6, 10), (6, 11), (7, 10), (7, 11), (8, 10), (8, 11), (9, 9), (9, 11), (10, 10), (11, 11)]
def ov12c_tbl_GF : List (List (List (Int × Int))) := [
  [[(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [(0, 0)], [], [(0, 0)], [], [(0, 0)], [], [(-1, -1), (0, 0)], [], [(0, 0)], [], [(0, 0)]],
  [[], [], [(0, 0)], [], [], [], [(0, 0)], [(-1, -1)], [], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [], [(0, 0)], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [], [], [], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)], [(0, 0)], [(0, 0)]],
  [[], [], [], [], [], [(-1, 0)], [], [], [], [(-1, -1), (0, 0)], [], [(-1, -1), (0, 0)]],
  [[], [], [], [], [], [(-1, 0)], [], [], [], [], [(-1, -1), (0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [], [], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [], [(0, 0)], [(-1, -1), (0, 0)]],
  [[(-1, 0)], [(-1, 0)], [], [], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [], [], [(0, 0)], [(0, 0)]],
  [[], [(-1, 0)], [], [], [], [(-1, 0)], [], [(-1, 0)], [], [(-1, 0), (0, 0)], [], [(0, 0)]],
  [[], [(-1, 0)], [(-1, 0)], [], [], [(-1, 0)], [(-1, 0)], [], [], [(-1, 0)], [(0, 0)], []],
  [[(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(-1, 0)], [(0, 0)]]
]
def ov12c_st_GF : List (List (Int × Int)) := [[(0, 0)], [(0, 0), (1, 1)], [(0, 0), (1, 0)]]
def ov12c_mat_GF : List (List Int) := [[88, -10, -1], [59, -4, 0], [57, -4, 2]]
def ov12c_w_GF : List Int := [1000000, -118004, -12769]

/-- The support box of a planar expansion with digits in `[−11, 11]²`, base 12: `[−2·12^k, 2·12^k)²`, margin 1. -/
theorem ov12_supp (D : List (Int × Int))
    (hD : ∀ d ∈ D, -((11 : Nat) : Int) ≤ d.1 ∧ d.1 ≤ ((11 : Nat) : Int) ∧ -((11 : Nat) : Int) ≤ d.2 ∧ d.2 ≤ ((11 : Nat) : Int))
    (k : Nat) : SuppMargin (expandP 12 D k) (-((2 * 12 ^ k : Nat) : Int)) (2 * (2 * 12 ^ k)) 1 := by
  have h := expandP_suppMargin 12 1 11 2 (by omega) (by omega) (by omega) D hD k
  have hlo : -((2 : Nat) : Int) * ((12 : Nat) : Int) ^ k = -((2 * 12 ^ k : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_pow, Int.neg_mul]
  have hw : 2 * 2 * 12 ^ k = 2 * (2 * 12 ^ k) := Nat.mul_assoc 2 2 (12 ^ k)
  rw [hlo, hw] at h
  exact h

/-- The three planar counts of `digit_ov12` (BND-36): `|P_k|·10000^k ≤ 2·P^k`, P = 801015, 762923, 803100. -/
theorem ov12_counts (k : Nat) :
    (cntPat (expandP 12 ov12c_D_FF k) [(0, 0)] (-((2 * 12 ^ k : Nat) : Int)) (2 * (2 * 12 ^ k))).toNat * 10000 ^ k ≤
      2 * 801015 ^ k ∧
    (cntPat (expandP 12 ov12c_D_GG k) [(0, 0)] (-((2 * 12 ^ k : Nat) : Int)) (2 * (2 * 12 ^ k))).toNat * 10000 ^ k ≤
      2 * 762923 ^ k ∧
    (cntPat (expandP 12 ov12c_D_GF k) [(0, 0)] (-((2 * 12 ^ k : Nat) : Int)) (2 * (2 * 12 ^ k))).toNat * 10000 ^ k ≤
      2 * 803100 ^ k := by
  refine ⟨?_, ?_, ?_⟩
  · exact automaton_lyapunov_toNat 12 1 11 2 (by omega) (by omega) (by omega) ov12c_D_FF
      (all_D_bounds 11 _ (by decide)) ov12c_tbl_FF (by decide) ov12c_st_FF ov12c_mat_FF ov12c_w_FF 801015 10000
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k
  · exact automaton_lyapunov_toNat 12 1 11 2 (by omega) (by omega) (by omega) ov12c_D_GG
      (all_D_bounds 11 _ (by decide)) ov12c_tbl_GG (by decide) ov12c_st_GG ov12c_mat_GG ov12c_w_GG 762923 10000
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k
  · exact automaton_lyapunov_toNat 12 1 11 2 (by omega) (by omega) (by omega) ov12c_D_GF
      (all_D_bounds 11 _ (by decide)) ov12c_tbl_GF (by decide) ov12c_st_GF ov12c_mat_GF ov12c_w_GF 803100 10000
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) k

/-- **The digit-reversed design in base 12 (`digit_ov12`), every level, every `M ≥ 1`, `s < 12^k`, every
    extension step `c` and every affine reading:**
    `S·10000^k ≤ 8·803100^k·(2CX + 1)(2CT + 1)(M + c)² + n·10000^k`, n = 2(M·12^k + c·s). -/
theorem base12_design_bound (k M c s A0 B0 : Nat) (hk : 1 ≤ k) (hM : 1 ≤ M) (hs : s < 12 ^ k) :
    distinctSumCount (2 * (M * 12 ^ k + c * s))
        (fun t => A0 * varLaneSeq (12 ^ k) (szF 12 k M c s) (digitVal 12 k base12_overlap_pi)
          (Wv 12 k base12_overlap_pi base12_overlap_e) t + B0) * 10000 ^ k ≤
      8 * 803100 ^ k * ((2 * CXk 12 k + 1) * ((2 * CTk 12 k + 1) * ((M + c) * (M + c)))) +
        2 * (M * 12 ^ k + c * s) * 10000 ^ k := by
  have h := digitRev_design_planar_bound 12 k M c s A0 B0 hk hM hs base12_overlap_pi base12_overlap_e ov12_valid
    ov12c_D_FF ov12c_D_GG ov12c_D_GF (all_range_cov 12 _ _ (by decide)) (all_range_cov 12 _ _ (by decide))
    (all_range_cov 12 _ _ (by decide)) (2 * 12 ^ k) (2 * 12 ^ k) (2 * 12 ^ k)
    (ov12_supp _ (all_D_bounds 11 _ (by decide)) k) (ov12_supp _ (all_D_bounds 11 _ (by decide)) k)
    (ov12_supp _ (all_D_bounds 11 _ (by decide)) k)
  obtain ⟨hF, hG, hGF⟩ := ov12_counts k
  have hpF : 801015 ^ k ≤ 803100 ^ k := Nat.pow_le_pow_left (by omega) k
  have hpG : 762923 ^ k ≤ 803100 ^ k := Nat.pow_le_pow_left (by omega) k
  generalize (2 * CXk 12 k + 1) * ((2 * CTk 12 k + 1) * ((M + c) * (M + c))) = K at h ⊢
  generalize (cntPat (expandP 12 ov12c_D_FF k) [(0, 0)] (-((2 * 12 ^ k : Nat) : Int)) (2 * (2 * 12 ^ k))).toNat = NF at h hF
  generalize (cntPat (expandP 12 ov12c_D_GG k) [(0, 0)] (-((2 * 12 ^ k : Nat) : Int)) (2 * (2 * 12 ^ k))).toNat = NG at h hG
  generalize (cntPat (expandP 12 ov12c_D_GF k) [(0, 0)] (-((2 * 12 ^ k : Nat) : Int)) (2 * (2 * 12 ^ k))).toNat = NGF at h hGF
  generalize distinctSumCount _ _ = S at h ⊢
  generalize 10000 ^ k = Qk at hF hG hGF ⊢
  generalize 803100 ^ k = P at hpF hpG hGF ⊢
  generalize 801015 ^ k = P1 at hpF hF
  generalize 762923 ^ k = P2 at hpG hG
  have h1 : S * Qk ≤ ((NF + NG + 2 * NGF) * K + 2 * (M * 12 ^ k + c * s)) * Qk := Nat.mul_le_mul_right Qk h
  have h2 : ((NF + NG + 2 * NGF) * K + 2 * (M * 12 ^ k + c * s)) * Qk =
      (NF * Qk + NG * Qk + 2 * (NGF * Qk)) * K + 2 * (M * 12 ^ k + c * s) * Qk := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm K Qk]
  have h3 : NF * Qk + NG * Qk + 2 * (NGF * Qk) ≤ 8 * P := by omega
  have h4 := Nat.mul_le_mul_right K h3
  omega

theorem exists_level (b : Nat) (hb : 2 ≤ b) : ∀ N, 1 ≤ N → ∃ k, b ^ k ≤ N ∧ N < b ^ (k + 1)
  | 0, h => absurd h (by omega)
  | N + 1, _ => by
    by_cases h0 : N = 0
    · subst h0; exact ⟨0, by simp, by simp; omega⟩
    · obtain ⟨k, h1, h2⟩ := exists_level b hb N (by omega)
      by_cases h3 : N + 1 < b ^ (k + 1)
      · exact ⟨k, by omega, h3⟩
      · refine ⟨k + 1, by omega, ?_⟩
        have e : b ^ (k + 1 + 1) = b ^ (k + 1) * b := Nat.pow_succ b (k + 1)
        have : b ^ (k + 1) * 2 ≤ b ^ (k + 1) * b := Nat.mul_le_mul_left _ hb
        omega

theorem rangeSum_congr_from (π π' : Nat → Nat) (N0 : Nat) (h : ∀ i, i < N0 → π i = π' i) :
    ∀ a len, a + len ≤ N0 → rangeSum π a len = rangeSum π' a len
  | _, 0, _ => rfl
  | a, len + 1, hb => by
    simp only [rangeSum]
    rw [rangeSum_congr_from π π' N0 h a len (by omega), h (a + len) (by omega)]

theorem distinctSumCount_congr' (N0 : Nat) (f g : Nat → Nat) (h : ∀ i, i < N0 → f i = g i) :
    distinctSumCount N0 f = distinctSumCount N0 g := by
  have hall : allConsecSums N0 f = allConsecSums N0 g := by
    unfold allConsecSums
    apply flatMap_congr_eq
    intro u hu
    have hu' := List.mem_range.mp hu
    apply List.map_congr_left
    intro d hd
    have hd' := List.mem_range.mp hd
    unfold segSum
    exact rangeSum_congr_from f g N0 h u _ (by omega)
  simp [distinctSumCount, hall]

/-- The constant of the every-size bound: `(2CX + 1)(2CT + 1)·12²`, CX = 48k, CT = 576k(k+1) + 48k. -/
def Kb12 (k : Nat) : Nat := (2 * CXk 12 k + 1) * ((2 * CTk 12 k + 1) * (12 * 12))

/-- **METH-114 at every size, base 12 (`base12_every_n_bound`).** For every n ≥ 24 there is a permutation π
    of 1 .. n, and the level k with 2·12^k ≤ n < 2·12^(k+1), such that in #34 and in the odd reading 2v + 1
      S·10000^k ≤ 8·803100^k·Kb12(k) + 2n·10000^k,   Kb12(k) = (96k + 1)(1152k(k+1) + 96k + 1)·144:
    g(n), g_odd(n) = O(n^(log_12 80.31)·(log n)³), log_12 80.31 = 1.765014 (BND-36's level exponent), at every n. -/
theorem base12_every_n_bound (n : Nat) (hn : 24 ≤ n) :
    ∃ π : Nat → Nat, ∃ k, 1 ≤ k ∧ 2 * 12 ^ k ≤ n ∧ n < 2 * 12 ^ (k + 1) ∧ IsPerm n π ∧
      distinctSumCount n π * 10000 ^ k ≤ 8 * 803100 ^ k * Kb12 k + 2 * n * 10000 ^ k ∧
      distinctSumCount n (fun i => 2 * π i + 1) * 10000 ^ k ≤ 8 * 803100 ^ k * Kb12 k + 2 * n * 10000 ^ k := by
  obtain ⟨k, hk1, hk2⟩ := exists_level 12 (by omega) (n / 2) (by omega)
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk2; omega
    · exact h0
  have hpos : 0 < 12 ^ k := Nat.one_le_pow k 12 (by omega)
  have hpow : 12 ^ (k + 1) = 12 ^ k * 12 := Nat.pow_succ 12 k
  let M := n / 2 / 12 ^ k
  let s := n / 2 % 12 ^ k
  have hNs : 12 ^ k * M + s = n / 2 := Nat.div_add_mod (n / 2) (12 ^ k)
  have hM1 : 1 ≤ M := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  have hM11 : M ≤ 11 := by
    have : n / 2 / 12 ^ k < 12 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [hpow] at hk2; rw [Nat.mul_comm]; exact hk2)
    omega
  have hs : s < 12 ^ k := Nat.mod_lt _ hpos
  have hN : 2 * (M * 12 ^ k + 1 * s) = 2 * (n / 2) := by rw [Nat.mul_comm M]; omega
  have hlev1 : 2 * 12 ^ k ≤ n := by omega
  have hlev2 : n < 2 * 12 ^ (k + 1) := by omega
  -- the constant
  have hKle : (2 * CXk 12 k + 1) * ((2 * CTk 12 k + 1) * ((M + 1) * (M + 1))) ≤ Kb12 k := by
    unfold Kb12
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (by omega) (by omega)
  have hKle' := Nat.mul_le_mul_left (8 * 803100 ^ k) hKle
  -- the design at 2·⌊n/2⌋
  let D := varLaneSeq (12 ^ k) (szF 12 k M 1 s) (digitVal 12 k base12_overlap_pi)
    (Wv 12 k base12_overlap_pi base12_overlap_e)
  have hVY := upperVY_of_pattern 12 k base12_overlap_pi base12_overlap_e ov12_valid
  have hsz : szF 12 k M 1 s = fun v => M + (if decide (digitRev 12 k v < s) then 1 else 0) := by
    funext v; simp [szF, ext]
  have hperm : IsPerm (2 * (M * 12 ^ k + s)) D := by
    have := digitRev_design_isPerm 12 k M s (by omega) hM1 (by omega) _ _ hVY
    simp only [D]; rw [hsz]; exact this
  have hb34 := base12_design_bound k M 1 s 1 0 hk hM1 hs
  have hbodd := base12_design_bound k M 1 s 2 1 hk hM1 hs
  have hcongr1 : distinctSumCount (2 * (M * 12 ^ k + 1 * s)) (fun t => 1 * D t + 0) =
      distinctSumCount (2 * (M * 12 ^ k + 1 * s)) D := by
    apply distinctSumCount_congr'; intro i _; simp
  rw [hcongr1] at hb34
  rw [hN] at hb34 hbodd
  rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
  · -- even n = 2⌊n/2⌋
    have hn2 : 2 * (n / 2) = n := by omega
    rw [hn2] at hb34 hbodd
    refine ⟨D, k, hk, hlev1, hlev2, ?_, ?_, ?_⟩
    · have : 2 * (M * 12 ^ k + s) = n := by omega
      rw [← this]; exact hperm
    · have : n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by
        rw [Nat.mul_assoc 2]; omega
      omega
    · have : n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by
        rw [Nat.mul_assoc 2]; omega
      have hD : distinctSumCount n (fun i => 2 * D i + 1) =
          distinctSumCount n (fun t => 2 * varLaneSeq (12 ^ k) (szF 12 k M 1 s) (digitVal 12 k base12_overlap_pi)
            (Wv 12 k base12_overlap_pi base12_overlap_e) t + 1) := rfl
      rw [hD]
      omega
  · -- odd n = 2⌊n/2⌋ + 1: one more value at the end
    have hn2 : 2 * (n / 2) + 1 = n := by omega
    let L := varLaneList (12 ^ k) (szF 12 k M 1 s) (digitVal 12 k base12_overlap_pi)
      (Wv 12 k base12_overlap_pi base12_overlap_e)
    have hoffs : offs (szF 12 k M 1 s) (12 ^ k) = M * 12 ^ k + s := by
      have := n_eq 12 k M 1 s (by omega) (by omega); omega
    have hWlt : ∀ u, u < 12 ^ k → Wv 12 k base12_overlap_pi base12_overlap_e u < 12 ^ k :=
      fun u hu => Wv_lt 12 k _ _ ov12_valid u hu
    have hWinj : ∀ u1 u2, u1 < 12 ^ k → u2 < 12 ^ k → Wv 12 k base12_overlap_pi base12_overlap_e u1 =
        Wv 12 k base12_overlap_pi base12_overlap_e u2 → u1 = u2 := by
      intro u1 u2 h1 h2 heq
      have y1 := hVY.2.2.2.1 u1 h1; have y2 := hVY.2.2.2.1 u2 h2
      unfold Wv at heq
      exact hVY.2.2.2.2.1 u1 u2 h1 h2 (by omega)
    have hWsurj : ∀ v, v < 12 ^ k → ∃ u, u < 12 ^ k ∧ Wv 12 k base12_overlap_pi base12_overlap_e u = v := by
      intro v hv
      obtain ⟨u, hu, hy⟩ := hVY.2.2.2.2.2 (2 * 12 ^ k - v) (by omega) (by omega)
      exact ⟨u, hu, by unfold Wv; omega⟩
    have hpermA := varLane_append_isPerm (12 ^ k) (szF 12 k M 1 s) (digitVal 12 k base12_overlap_pi)
      (Wv 12 k base12_overlap_pi base12_overlap_e) (fun v _ => szF_pos 12 k M 1 s v hM1)
      hVY.1 hVY.2.1 hVY.2.2.1 hWlt hWinj hWsurj
    rw [hoffs] at hpermA
    let π := fun i => (L ++ [2 * (M * 12 ^ k + s) + 1]).getD i 0
    have hLlen : L.length = 2 * (M * 12 ^ k + s) := by
      have hp := varLane_perm (12 ^ k) (szF 12 k M 1 s) (digitVal 12 k base12_overlap_pi)
        (Wv 12 k base12_overlap_pi base12_overlap_e) (fun v _ => szF_pos 12 k M 1 s v hM1)
        hVY.1 hVY.2.1 hVY.2.2.1 hWlt hWinj hWsurj
      rw [hp.length_eq, List.length_range', hoffs]
    have hagree : ∀ i, i < 2 * (n / 2) → π i = D i := by
      intro i hi
      have hi' : i < L.length := by omega
      show (L ++ [2 * (M * 12 ^ k + s) + 1]).getD i 0 = L.getD i 0
      simp only [List.getD]; rw [List.getElem?_append_left hi']
    have hN0 : 2 * (M * 12 ^ k + s) + 1 = n := by omega
    refine ⟨π, k, hk, hlev1, hlev2, ?_, ?_, ?_⟩
    · rw [← hN0]; exact hpermA
    · have ht := E34AllNMin.append_tail_distinctSumCount_le (2 * (n / 2)) 1 π
      rw [hn2] at ht
      rw [distinctSumCount_congr' _ π D hagree] at ht
      have e1 : (distinctSumCount n π) * 10000 ^ k ≤
          (distinctSumCount (2 * (n / 2)) D + 1 * n) * 10000 ^ k := Nat.mul_le_mul_right _ ht
      rw [Nat.add_mul] at e1
      have : 2 * (n / 2) * 10000 ^ k + 1 * n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by
        rw [Nat.one_mul, ← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
      omega
    · have ht := E34AllNMin.append_tail_distinctSumCount_le (2 * (n / 2)) 1 (fun i => 2 * π i + 1)
      rw [hn2] at ht
      have hc : distinctSumCount (2 * (n / 2)) (fun i => 2 * π i + 1) =
          distinctSumCount (2 * (n / 2)) (fun t => 2 * varLaneSeq (12 ^ k) (szF 12 k M 1 s)
            (digitVal 12 k base12_overlap_pi) (Wv 12 k base12_overlap_pi base12_overlap_e) t + 1) :=
        distinctSumCount_congr' _ _ _ (fun i hi => by
          show 2 * π i + 1 = 2 * D i + 1
          rw [hagree i hi])
      rw [hc] at ht
      have e1 := Nat.mul_le_mul_right (10000 ^ k) ht
      rw [Nat.add_mul] at e1
      have : 2 * (n / 2) * 10000 ^ k + 1 * n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by
        rw [Nat.one_mul, ← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
      omega

/-- The constant of the 5:3 bound: `(2CX + 1)(2CT + 1)·25²` (lowest size M ≤ 23, step c = 2). -/
def Kb12f (k : Nat) : Nat := (2 * CXk 12 k + 1) * ((2 * CTk 12 k + 1) * (25 * 25))

/-- **The same at every n ≡ 0, 1 (mod 4) inside `MIN-5:3` (`base12_fiveThree_bound`).** The two-pair extension
    (CNT-36) of `digit_ov12` is a 5:3 permutation (`FixedParityZero`), and
      S·10000^k ≤ 8·803100^k·Kb12f(k) + 2n·10000^k,   4·12^k ≤ n < 52·12^k:
    the 5:3 minimum is O(n^(1.765014 + o(1))) at every n ≡ 0, 1 (mod 4), n ≥ 48. -/
theorem base12_fiveThree_bound (n : Nat) (hn : 48 ≤ n) (h4 : n % 4 = 0 ∨ n % 4 = 1) :
    ∃ π : Nat → Nat, ∃ k, 1 ≤ k ∧ 4 * 12 ^ k ≤ n ∧ n < 52 * 12 ^ k ∧ IsPerm n π ∧ FixedParityZero n π ∧
      distinctSumCount n π * 10000 ^ k ≤ 8 * 803100 ^ k * Kb12f k + 2 * n * 10000 ^ k := by
  -- the even part n0 = 4⌊n/4⌋
  obtain ⟨k, M, s, hMe, hM2, hMb, hs, heq, hperm, h53⟩ :=
    every_size_mod4_fiveThree 12 base12_overlap_pi base12_overlap_e ov12_valid (4 * (n / 4)) (by omega) (by omega)
  have hpos : 0 < 12 ^ k := Nat.one_le_pow k 12 (by omega)
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hs heq; omega
    · exact h0
  have hsz : szF 12 k M 2 s = fun v => M + (if decide (digitRev 12 k v < s) then 2 else 0) := by
    funext v; unfold szF ext; split <;> simp_all
  have hWeq : Wv 12 k base12_overlap_pi base12_overlap_e = fun u => 2 * 12 ^ k - yVal 12 k base12_overlap_pi base12_overlap_e u := rfl
  have hb := base12_design_bound k M 2 s 1 0 hk (by omega) hs
  rw [hsz, hWeq] at hb
  rw [← heq] at hb
  have hcongr : distinctSumCount (4 * (n / 4)) (fun t => 1 * varLaneSeq (12 ^ k)
      (fun v => M + (if decide (digitRev 12 k v < s) then 2 else 0)) (digitVal 12 k base12_overlap_pi)
      (fun u => 2 * 12 ^ k - yVal 12 k base12_overlap_pi base12_overlap_e u) t + 0) =
      distinctSumCount (4 * (n / 4)) (varLaneSeq (12 ^ k)
      (fun v => M + (if decide (digitRev 12 k v < s) then 2 else 0)) (digitVal 12 k base12_overlap_pi)
      (fun u => 2 * 12 ^ k - yVal 12 k base12_overlap_pi base12_overlap_e u)) := by
    apply distinctSumCount_congr'; intro i _; simp
  rw [hcongr] at hb
  have hKle : (2 * CXk 12 k + 1) * ((2 * CTk 12 k + 1) * ((M + 2) * (M + 2))) ≤ Kb12f k := by
    unfold Kb12f
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (by omega) (by omega)
  have hKle' := Nat.mul_le_mul_left (8 * 803100 ^ k) hKle
  have hlo : 4 * 12 ^ k ≤ 4 * (n / 4) := by
    have : 2 * 12 ^ k ≤ M * 12 ^ k := Nat.mul_le_mul_right _ hM2
    omega
  have hhi : 4 * (n / 4) + 1 < 52 * 12 ^ k := by
    have : M * 12 ^ k ≤ 23 * 12 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases h4 with h0 | h1
  · have hn0 : 4 * (n / 4) = n := by omega
    rw [hn0] at hb hperm h53 hlo hhi
    refine ⟨_, k, hk, hlo, by omega, hperm, h53, ?_⟩
    have : n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by rw [Nat.mul_assoc 2]; omega
    omega
  · -- n ≡ 1 (mod 4): one more (odd) value at the end
    have hn1 : 4 * (n / 4) + 1 = n := by omega
    have hVY := upperVY_of_pattern 12 k base12_overlap_pi base12_overlap_e ov12_valid
    let size := fun v => M + (if decide (digitRev 12 k v < s) then 2 else 0)
    let W := fun u => 2 * 12 ^ k - yVal 12 k base12_overlap_pi base12_overlap_e u
    have hWlt : ∀ u, u < 12 ^ k → W u < 12 ^ k := fun u hu => Wv_lt 12 k _ _ ov12_valid u hu
    have hWinj : ∀ u1 u2, u1 < 12 ^ k → u2 < 12 ^ k → W u1 = W u2 → u1 = u2 := by
      intro u1 u2 h1' h2' heq'
      have y1 := hVY.2.2.2.1 u1 h1'; have y2 := hVY.2.2.2.1 u2 h2'
      exact hVY.2.2.2.2.1 u1 u2 h1' h2' (by simp only [W] at heq'; omega)
    have hWsurj : ∀ v, v < 12 ^ k → ∃ u, u < 12 ^ k ∧ W u = v := by
      intro v hv
      obtain ⟨u, hu, hy⟩ := hVY.2.2.2.2.2 (2 * 12 ^ k - v) (by omega) (by omega)
      exact ⟨u, hu, by simp only [W]; omega⟩
    have hsize1 : ∀ v, v < 12 ^ k → 1 ≤ size v := fun v _ => by simp only [size]; omega
    have hoffs : offs size (12 ^ k) = M * 12 ^ k + 2 * s := by
      have h := offs_extended_step M 2 (12 ^ k) (fun v => decide (digitRev 12 k v < s))
      rw [digitRev_count 12 k s (by omega) (by omega)] at h
      exact h
    let L := varLaneList (12 ^ k) size (digitVal 12 k base12_overlap_pi) W
    have hLlen : L.length = 4 * (n / 4) := by
      have hp := varLane_perm (12 ^ k) size (digitVal 12 k base12_overlap_pi) W hsize1
        hVY.1 hVY.2.1 hVY.2.2.1 hWlt hWinj hWsurj
      rw [hp.length_eq, List.length_range', hoffs]; omega
    let π := fun i => (L ++ [n]).getD i 0
    have hpermA := varLane_append_isPerm (12 ^ k) size (digitVal 12 k base12_overlap_pi) W hsize1
      hVY.1 hVY.2.1 hVY.2.2.1 hWlt hWinj hWsurj
    have hnn : 2 * offs size (12 ^ k) + 1 = n := by omega
    rw [hnn] at hpermA
    have hL53 := varLaneList_fiveThree (12 ^ k) size (digitVal 12 k base12_overlap_pi) W
      (fun v _ => by simp only [size]; split <;> omega) hVY.1 (fun u hu => by have := hWlt u hu; omega)
    have h53A := fiveThree_of_list (L ++ [n]) (fiveThree_append_odd L n (by omega) hL53)
    rw [List.length_append, hLlen, List.length_singleton, hn1] at h53A
    have hagree : ∀ i, i < 4 * (n / 4) → π i = varLaneSeq (12 ^ k) size (digitVal 12 k base12_overlap_pi) W i := by
      intro i hi
      have hi' : i < L.length := by omega
      show (L ++ [n]).getD i 0 = L.getD i 0
      simp only [List.getD]; rw [List.getElem?_append_left hi']
    refine ⟨π, k, hk, by omega, by omega, hpermA, h53A, ?_⟩
    have ht := E34AllNMin.append_tail_distinctSumCount_le (4 * (n / 4)) 1 π
    rw [hn1] at ht
    rw [distinctSumCount_congr' _ π _ hagree] at ht
    have e1 := Nat.mul_le_mul_right (10000 ^ k) ht
    rw [Nat.add_mul] at e1
    have : 4 * (n / 4) * 10000 ^ k + 1 * n * 10000 ^ k ≤ 2 * n * 10000 ^ k := by
      rw [Nat.one_mul, ← Nat.add_mul]; apply Nat.mul_le_mul_right; omega
    have hb' : distinctSumCount (4 * (n / 4)) (varLaneSeq (12 ^ k) size (digitVal 12 k base12_overlap_pi) W) *
        10000 ^ k ≤ 8 * 803100 ^ k * ((2 * CXk 12 k + 1) * ((2 * CTk 12 k + 1) * ((M + 2) * (M + 2)))) +
        4 * (n / 4) * 10000 ^ k := hb
    omega

end E34VarLaneCount

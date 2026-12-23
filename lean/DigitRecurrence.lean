/-
DigitRecurrence.lean: the two-state step of the base-3 digit expansion, and its recurrence (2026-12-16; CNT-20,
METH-106, FAM-159; the derivation is synthesis/digit_recurrence.md).

Core Lean 4.37 only: no Mathlib, no `sorry`, no `native_decide`. Check it with `lean -M 4000 DigitRecurrence.lean`
(about 2 s); every theorem depends only on [propext, Classical.choice, Quot.sound], and `D3_eq` on none.

The digit set D is computed from the base-3 pattern of `min_digit.py` (π = (2, 0, 1), e = (1, 2), φ = (0, 1, 1)):
D = {(c − c′, φ(c) − φ(c′) + π(c))} (`D3`, `D3_eq`). A finite set X ⊂ Z² is a predicate `X : Int → Int → Bool`,
counted over a box [lo, lo + w)² (`cnt`) that holds it with a margin of 1 (`Supp`). `step X` is D + 3X (`step_iff`).

* `card_step`:  |D + 3X| + N(X) = 8 |X|
* `nbr_step`:   N(D + 3X) = 4 |X| + N(X),   N(X) = #{z ∈ X : z + (1, 0) ∈ X}
  for EVERY finite X (inside a box with a margin of 1); the box of D + 3X is the box of X times 3.
* `a_rec`:      a_(K+2) = 9 a_(K+1) − 12 a_K for a_K = |P_K|, P_0 = {0}, P_(K+1) = D + 3 P_K (`Pseq`)
* `a_n_pair`:   (a_K, N_K) is the two-state recurrence (a, N) ↦ (8a − N, 4a + N) from (1, 0), at every K
* `a_values`:   a_1, …, a_8 = 8, 60, 444, 3276, 24156, 178092, 1312956, 9679500
* `lattice_cell_constants`: the exact constants of the base-3 digit lane design by the lattice cells (2/9, 5/27,
  37/243, 91/729, 671/6561, 1649/19683; `sequences/lane_cell_constants.csv`, `synthesis/digit_levels.log`) equal
  a_K / (4 · 9^K) for K = 1 … 6: a check of the numbers.

Not formalized here: that the constant of the lane design is |P_K| / (4 · 9^K) at every K (Theorem 1 of
`digit_recurrence.md`: the level functions, the count of the x-to-x and y-to-y runs, no shared value), and the
automata of the other bases (METH-106, ARGUMENT).
-/
namespace E34DigitRecurrence

def pi3 : Nat → Int | 0 => 2 | 1 => 0 | _ => 1
def e3 : Nat → Int | 0 => 1 | _ => 2
def phi3 : Nat → Int
  | 0 => 0
  | c + 1 => phi3 c + (pi3 c + e3 c - 2)
def D3 : List (Int × Int) :=
  (List.range 3).flatMap (fun (c : Nat) => (List.range 3).map (fun (d : Nat) => (Int.ofNat c - Int.ofNat d, phi3 c - phi3 d + pi3 c)))
theorem D3_eq : D3 = [(0,2), (-1,1), (-2,1), (1,1), (0,0), (-1,0), (2,2), (1,1), (0,1)] := by decide
def step (X : Int → Int → Bool) (y1 y2 : Int) : Bool :=
  D3.any (fun d => decide ((y1 - d.1) % 3 = 0) && decide ((y2 - d.2) % 3 = 0) && X ((y1 - d.1) / 3) ((y2 - d.2) / 3))

theorem sub_assoc3 (z r d : Int) : 3 * z + r - d = 3 * z + (r - d) := by omega
theorem emod3 (z c : Int) : (3 * z + c) % 3 = c % 3 := by omega
theorem div3 (z c : Int) : (3 * z + c) / 3 = z + c / 3 := by omega

macro "res_tac" : tactic => `(tactic| (simp only [step, D3_eq, List.any_cons, List.any_nil, sub_assoc3, emod3, div3]; simp <;> (try simp [Bool.or_comm])))

theorem step00 (X : Int → Int → Bool) (z1 z2 : Int) : step X (3 * z1 + 0) (3 * z2 + 0) = X z1 z2 := by res_tac
theorem step01 (X : Int → Int → Bool) (z1 z2 : Int) : step X (3 * z1 + 0) (3 * z2 + 1) = X z1 z2 := by res_tac
theorem step02 (X : Int → Int → Bool) (z1 z2 : Int) : step X (3 * z1 + 0) (3 * z2 + 2) = X z1 z2 := by res_tac
theorem step10 (X : Int → Int → Bool) (z1 z2 : Int) : step X (3 * z1 + 1) (3 * z2 + 0) = false := by res_tac
theorem step11 (X : Int → Int → Bool) (z1 z2 : Int) : step X (3 * z1 + 1) (3 * z2 + 1) = (X z1 z2 || X (z1 + 1) z2) := by res_tac
theorem step12 (X : Int → Int → Bool) (z1 z2 : Int) : step X (3 * z1 + 1) (3 * z2 + 2) = false := by res_tac
theorem step20 (X : Int → Int → Bool) (z1 z2 : Int) : step X (3 * z1 + 2) (3 * z2 + 0) = X (z1 + 1) z2 := by res_tac
theorem step21 (X : Int → Int → Bool) (z1 z2 : Int) : step X (3 * z1 + 2) (3 * z2 + 1) = X (z1 + 1) z2 := by res_tac
theorem step22 (X : Int → Int → Bool) (z1 z2 : Int) : step X (3 * z1 + 2) (3 * z2 + 2) = X z1 z2 := by res_tac

/-- X is supported strictly inside the box [lo, lo + w)²: on [lo + 1, lo + w − 1)² -/
def Supp (X : Int → Int → Bool) (lo : Int) (w : Nat) : Prop :=
  ∀ z1 z2, X z1 z2 = true → lo + 1 ≤ z1 ∧ z1 + 2 ≤ lo + w ∧ lo + 1 ≤ z2 ∧ z2 + 2 ≤ lo + w

theorem supp_step (X : Int → Int → Bool) (lo : Int) (w : Nat) (h : Supp X lo w) :
    Supp (step X) (3 * lo) (3 * w) := by
  intro y1 y2 hy
  simp only [step, D3_eq, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hy
  have hw : ((3 * w : Nat) : Int) = 3 * (w : Int) := by omega
  rw [hw]
  rcases hy with ⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩ |
      ⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩ <;>
    (have b := h _ _ a3; omega)

/-! ### Counting over boxes -/

/-- Σ_{i < w} f (lo + i) -/
def sumR (f : Int → Nat) (lo : Int) : Nat → Nat
  | 0 => 0
  | w + 1 => sumR f lo w + f (lo + w)

theorem sumR_add (f g : Int → Nat) (lo : Int) : ∀ w, sumR (fun y => f y + g y) lo w = sumR f lo w + sumR g lo w
  | 0 => rfl
  | w + 1 => by simp only [sumR, sumR_add f g lo w]; omega

theorem sumR_congr (f g : Int → Nat) (lo : Int) (h : ∀ y, f y = g y) (w : Nat) : sumR f lo w = sumR g lo w := by
  have : f = g := funext h
  rw [this]

theorem sumR_zero (lo : Int) : ∀ w, sumR (fun _ => 0) lo w = 0
  | 0 => rfl
  | w + 1 => by simp only [sumR, sumR_zero lo w]

theorem sumR_front (f : Int → Nat) (lo : Int) : ∀ w, sumR f lo (w + 1) = f lo + sumR f (lo + 1) w
  | 0 => by simp [sumR]
  | w + 1 => by
    have ih := sumR_front f lo w
    simp only [sumR] at ih ⊢
    have e : lo + 1 + (w : Int) = lo + ((w + 1 : Nat) : Int) := by omega
    rw [ih, e]; omega

/-- a function that vanishes at lo and at lo + w has the same sum on [lo, lo + w) and [lo + 1, lo + w + 1) -/
theorem sumR_window (f : Int → Nat) (lo : Int) (w : Nat) (h0 : f lo = 0) (hw : f (lo + w) = 0) :
    sumR f (lo + 1) w = sumR f lo w := by
  have a := sumR_front f lo w
  have b : sumR f lo (w + 1) = sumR f lo w + f (lo + w) := rfl
  omega

theorem sumR_shift (f : Int → Nat) (lo : Int) : ∀ w, sumR (fun z => f (z + 1)) lo w = sumR f (lo + 1) w
  | 0 => rfl
  | w + 1 => by
    simp only [sumR, sumR_shift f lo w]
    have e : lo + (w : Int) + 1 = lo + 1 + (w : Int) := by omega
    rw [e]

theorem sumR_res3 (f : Int → Nat) (lo : Int) : ∀ w,
    sumR f (3 * lo) (3 * w) = sumR (fun z => f (3 * z + 0)) lo w + sumR (fun z => f (3 * z + 1)) lo w
      + sumR (fun z => f (3 * z + 2)) lo w
  | 0 => rfl
  | w + 1 => by
    have ih := sumR_res3 f lo w
    have e : 3 * (w + 1) = 3 * w + 1 + 1 + 1 := by omega
    rw [e]
    simp only [sumR]
    rw [ih]
    have e0 : 3 * lo + ((3 * w : Nat) : Int) = 3 * (lo + (w : Int)) + 0 := by omega
    have e1 : 3 * lo + ((3 * w + 1 : Nat) : Int) = 3 * (lo + (w : Int)) + 1 := by omega
    have e2 : 3 * lo + ((3 * w + 1 + 1 : Nat) : Int) = 3 * (lo + (w : Int)) + 2 := by omega
    rw [e0, e1, e2]; omega

/-- the number of points of X in the box [lo, lo + w)² -/
def cnt (X : Int → Int → Bool) (lo : Int) (w : Nat) : Nat :=
  sumR (fun y1 => sumR (fun y2 => if X y1 y2 then 1 else 0) lo w) lo w

theorem cnt_congr (X Y : Int → Int → Bool) (lo : Int) (w : Nat) (h : ∀ a b, X a b = Y a b) : cnt X lo w = cnt Y lo w := by
  have : X = Y := funext (fun a => funext (fun b => h a b))
  rw [this]

theorem cnt_false (lo : Int) (w : Nat) : cnt (fun _ _ => false) lo w = 0 := by
  simp only [cnt]
  simp [sumR_zero]

/-- inclusion–exclusion: |X ∪ Y| + |X ∩ Y| = |X| + |Y| -/
theorem cnt_or_and (X Y : Int → Int → Bool) (lo : Int) (w : Nat) :
    cnt (fun a b => X a b || Y a b) lo w + cnt (fun a b => X a b && Y a b) lo w = cnt X lo w + cnt Y lo w := by
  simp only [cnt]
  rw [← sumR_add, ← sumR_add]
  apply sumR_congr; intro a
  rw [← sumR_add, ← sumR_add]
  apply sumR_congr; intro b
  by_cases hx : X a b = true <;> by_cases hy : Y a b = true <;> simp_all

/-- the residue split of the box [3 lo, 3 lo + 3 w)² into the nine classes mod 3 -/
theorem cnt_res3 (X : Int → Int → Bool) (lo : Int) (w : Nat) :
    cnt X (3 * lo) (3 * w) =
      (cnt (fun z1 z2 => X (3 * z1 + 0) (3 * z2 + 0)) lo w + cnt (fun z1 z2 => X (3 * z1 + 0) (3 * z2 + 1)) lo w
        + cnt (fun z1 z2 => X (3 * z1 + 0) (3 * z2 + 2)) lo w)
      + (cnt (fun z1 z2 => X (3 * z1 + 1) (3 * z2 + 0)) lo w + cnt (fun z1 z2 => X (3 * z1 + 1) (3 * z2 + 1)) lo w
        + cnt (fun z1 z2 => X (3 * z1 + 1) (3 * z2 + 2)) lo w)
      + (cnt (fun z1 z2 => X (3 * z1 + 2) (3 * z2 + 0)) lo w + cnt (fun z1 z2 => X (3 * z1 + 2) (3 * z2 + 1)) lo w
        + cnt (fun z1 z2 => X (3 * z1 + 2) (3 * z2 + 2)) lo w) := by
  simp only [cnt]
  rw [sumR_res3]
  have inner : ∀ y1, sumR (fun y2 => if X y1 y2 then 1 else 0) (3 * lo) (3 * w)
      = sumR (fun z2 => if X y1 (3 * z2 + 0) then 1 else 0) lo w + sumR (fun z2 => if X y1 (3 * z2 + 1) then 1 else 0) lo w
        + sumR (fun z2 => if X y1 (3 * z2 + 2) then 1 else 0) lo w := fun y1 => sumR_res3 _ lo w
  simp only [inner, sumR_add]

/-- translation by e₁ keeps the count when X is supported inside the box -/
theorem cnt_shift (X : Int → Int → Bool) (lo : Int) (w : Nat) (h : Supp X lo w) :
    cnt (fun z1 z2 => X (z1 + 1) z2) lo w = cnt X lo w := by
  simp only [cnt]
  rw [sumR_shift (fun y1 => sumR (fun y2 => if X y1 y2 then 1 else 0) lo w)]
  apply sumR_window
  · have : ∀ y2, (if X lo y2 then 1 else 0) = 0 := by
      intro y2
      cases hx : X lo y2
      · rfl
      · have := h _ _ hx; omega
    rw [sumR_congr _ _ lo this, sumR_zero]
  · have : ∀ y2, (if X (lo + w) y2 then 1 else 0) = 0 := by
      intro y2
      cases hx : X (lo + w) y2
      · rfl
      · have := h _ _ hx; omega
    rw [sumR_congr _ _ lo this, sumR_zero]

/-! ### The two-state step -/

/-- N(X): the points of X whose right neighbour (z₁ + 1, z₂) is also in X -/
def nbr (X : Int → Int → Bool) (lo : Int) (w : Nat) : Nat := cnt (fun z1 z2 => X z1 z2 && X (z1 + 1) z2) lo w

/-- |D + 3X| + N(X) = 8 |X| -/
theorem card_step (X : Int → Int → Bool) (lo : Int) (w : Nat) (h : Supp X lo w) :
    cnt (step X) (3 * lo) (3 * w) + nbr X lo w = 8 * cnt X lo w := by
  rw [cnt_res3]
  rw [cnt_congr _ X lo w (fun a b => step00 X a b), cnt_congr _ X lo w (fun a b => step01 X a b),
    cnt_congr _ X lo w (fun a b => step02 X a b), cnt_congr _ (fun _ _ => false) lo w (fun a b => step10 X a b),
    cnt_congr _ (fun a b => X a b || X (a + 1) b) lo w (fun a b => step11 X a b),
    cnt_congr _ (fun _ _ => false) lo w (fun a b => step12 X a b),
    cnt_congr _ (fun a b => X (a + 1) b) lo w (fun a b => step20 X a b),
    cnt_congr _ (fun a b => X (a + 1) b) lo w (fun a b => step21 X a b),
    cnt_congr _ X lo w (fun a b => step22 X a b), cnt_false, cnt_shift X lo w h]
  have ie := cnt_or_and X (fun a b => X (a + 1) b) lo w
  rw [cnt_shift X lo w h] at ie
  simp only [nbr]
  omega

/-- N(D + 3X) = 4 |X| + N(X) -/
theorem nbr_step (X : Int → Int → Bool) (lo : Int) (w : Nat) (h : Supp X lo w) :
    nbr (step X) (3 * lo) (3 * w) = 4 * cnt X lo w + nbr X lo w := by
  simp only [nbr]
  rw [cnt_res3]
  have r00 : ∀ a b : Int, (step X (3 * a + 0) (3 * b + 0) && step X (3 * a + 0 + 1) (3 * b + 0)) = false := by
    intro a b; rw [show (3 * a + 0 + 1 : Int) = 3 * a + 1 by omega, step00, step10]; cases X a b <;> rfl
  have r01 : ∀ a b : Int, (step X (3 * a + 0) (3 * b + 1) && step X (3 * a + 0 + 1) (3 * b + 1)) = X a b := by
    intro a b; rw [show (3 * a + 0 + 1 : Int) = 3 * a + 1 by omega, step01, step11]; cases X a b <;> rfl
  have r02 : ∀ a b : Int, (step X (3 * a + 0) (3 * b + 2) && step X (3 * a + 0 + 1) (3 * b + 2)) = false := by
    intro a b; rw [show (3 * a + 0 + 1 : Int) = 3 * a + 1 by omega, step02, step12]; cases X a b <;> rfl
  have r10 : ∀ a b : Int, (step X (3 * a + 1) (3 * b + 0) && step X (3 * a + 1 + 1) (3 * b + 0)) = false := by
    intro a b; rw [step10]; rfl
  have r11 : ∀ a b : Int, (step X (3 * a + 1) (3 * b + 1) && step X (3 * a + 1 + 1) (3 * b + 1)) = X (a + 1) b := by
    intro a b; rw [show (3 * a + 1 + 1 : Int) = 3 * a + 2 by omega, step11, step21]
    cases X a b <;> cases X (a + 1) b <;> rfl
  have r12 : ∀ a b : Int, (step X (3 * a + 1) (3 * b + 2) && step X (3 * a + 1 + 1) (3 * b + 2)) = false := by
    intro a b; rw [step12]; rfl
  have r20 : ∀ a b : Int, (step X (3 * a + 2) (3 * b + 0) && step X (3 * a + 2 + 1) (3 * b + 0)) = X (a + 1) b := by
    intro a b; rw [show (3 * a + 2 + 1 : Int) = 3 * (a + 1) + 0 by omega, step20, step00]; cases X (a + 1) b <;> rfl
  have r21 : ∀ a b : Int, (step X (3 * a + 2) (3 * b + 1) && step X (3 * a + 2 + 1) (3 * b + 1)) = X (a + 1) b := by
    intro a b; rw [show (3 * a + 2 + 1 : Int) = 3 * (a + 1) + 0 by omega, step21, step01]; cases X (a + 1) b <;> rfl
  have r22 : ∀ a b : Int, (step X (3 * a + 2) (3 * b + 2) && step X (3 * a + 2 + 1) (3 * b + 2)) = (X a b && X (a + 1) b) := by
    intro a b; rw [show (3 * a + 2 + 1 : Int) = 3 * (a + 1) + 0 by omega, step22, step02]
  rw [cnt_congr _ _ lo w r00, cnt_congr _ _ lo w r01, cnt_congr _ _ lo w r02, cnt_congr _ _ lo w r10,
    cnt_congr _ _ lo w r11, cnt_congr _ _ lo w r12, cnt_congr _ _ lo w r20, cnt_congr _ _ lo w r21,
    cnt_congr _ _ lo w r22, cnt_false, cnt_shift X lo w h]
  omega

/-! ### The expansion P_K = D + 3D + … + 3^(K−1) D and its recurrence -/

/-- P_0 = {0}, P_(K+1) = D + 3 P_K -/
def Pseq : Nat → Int → Int → Bool
  | 0 => fun y1 y2 => decide (y1 = 0) && decide (y2 = 0)
  | K + 1 => step (Pseq K)

/-- the box of P_K: [−3^K, 2·3^K)² -/
def lo (K : Nat) : Int := -((3 : Int) ^ K)
def wd (K : Nat) : Nat := 3 ^ (K + 1)

theorem lo_succ (K : Nat) : lo (K + 1) = 3 * lo K := by
  simp only [lo, Int.pow_succ]
  generalize (3 : Int) ^ K = t
  omega

theorem wd_succ (K : Nat) : wd (K + 1) = 3 * wd K := by
  simp only [wd, Nat.pow_succ]
  generalize 3 ^ K = t
  omega

theorem supp_seq : ∀ K, Supp (Pseq K) (lo K) (wd K)
  | 0 => by
    intro z1 z2 hz
    simp only [Pseq, Bool.and_eq_true, decide_eq_true_eq] at hz
    simp [lo, wd]; omega
  | K + 1 => by
    rw [lo_succ, wd_succ]
    exact supp_step _ _ _ (supp_seq K)

/-- a_K = |P_K| and N_K = N(P_K) -/
def a (K : Nat) : Nat := cnt (Pseq K) (lo K) (wd K)
def n (K : Nat) : Nat := nbr (Pseq K) (lo K) (wd K)

theorem a_step (K : Nat) : a (K + 1) + n K = 8 * a K := by
  simp only [a, n]
  rw [lo_succ, wd_succ]
  exact card_step _ _ _ (supp_seq K)

theorem n_step (K : Nat) : n (K + 1) = 4 * a K + n K := by
  simp only [a, n]
  rw [lo_succ, wd_succ]
  exact nbr_step _ _ _ (supp_seq K)

theorem a_zero : a 0 = 1 := by decide
theorem n_zero : n 0 = 0 := by decide

/-- the recurrence of FAM-159 in base 3 -/
theorem a_rec (K : Nat) : (a (K + 2) : Int) = 9 * a (K + 1) - 12 * a K := by
  have h1 : a (K + 2) + n (K + 1) = 8 * a (K + 1) := a_step (K + 1)
  have h2 : n (K + 1) = 4 * a K + n K := n_step K
  have h3 : a (K + 1) + n K = 8 * a K := a_step K
  omega

/-- `step X` is D + 3X -/
theorem step_iff (X : Int → Int → Bool) (y1 y2 : Int) :
    step X y1 y2 = true ↔ ∃ d ∈ D3, ∃ x1 x2 : Int, X x1 x2 = true ∧ y1 = d.1 + 3 * x1 ∧ y2 = d.2 + 3 * x2 := by
  constructor
  · intro h
    simp only [step, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨d, hd, ⟨h1, h2⟩, hx⟩ := h
    exact ⟨d, hd, _, _, hx, by omega, by omega⟩
  · intro ⟨d, hd, x1, x2, hx, e1, e2⟩
    simp only [step, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨d, hd, ⟨by omega, by omega⟩, ?_⟩
    have q1 : (y1 - d.1) / 3 = x1 := by omega
    have q2 : (y2 - d.2) / 3 = x2 := by omega
    rw [q1, q2]; exact hx

/-- the two-state recurrence itself: (a, N) ↦ (8a − N, 4a + N) from (1, 0) -/
def pair : Nat → Nat × Nat
  | 0 => (1, 0)
  | K + 1 => (8 * (pair K).1 - (pair K).2, 4 * (pair K).1 + (pair K).2)

/-- a_K and N_K are the two-state recurrence, at every K -/
theorem a_n_pair : ∀ K, a K = (pair K).1 ∧ n K = (pair K).2
  | 0 => ⟨a_zero, n_zero⟩
  | K + 1 => by
    obtain ⟨ha, hn⟩ := a_n_pair K
    have s := a_step K
    have t := n_step K
    simp only [pair]
    constructor <;> omega

theorem pair_values : (pair 1).1 = 8 ∧ (pair 2).1 = 60 ∧ (pair 3).1 = 444 ∧ (pair 4).1 = 3276 ∧ (pair 5).1 = 24156 ∧
    (pair 6).1 = 178092 ∧ (pair 7).1 = 1312956 ∧ (pair 8).1 = 9679500 := by decide

theorem a_values : a 1 = 8 ∧ a 2 = 60 ∧ a 3 = 444 ∧ a 4 = 3276 ∧ a 5 = 24156 ∧ a 6 = 178092 ∧ a 7 = 1312956 ∧
    a 8 = 9679500 := by
  rw [(a_n_pair 1).1, (a_n_pair 2).1, (a_n_pair 3).1, (a_n_pair 4).1, (a_n_pair 5).1, (a_n_pair 6).1,
    (a_n_pair 7).1, (a_n_pair 8).1]
  exact pair_values

/-- the exact constants of the lattice cells for the base-3 digit lane design (`sequences/lane_cell_constants.csv`,
`synthesis/digit_levels.log`: 2/9, 5/27, 37/243, 91/729, 671/6561, 1649/19683) are a_K / (4 · 9^K).  This checks the
numbers only; that c_K = a_K / (4 · 9^K) at every K is Theorem 1 of `synthesis/digit_recurrence.md` (not formalized). -/
theorem lattice_cell_constants :
    a 1 * 9 = 4 * 9 ^ 1 * 2 ∧ a 2 * 27 = 4 * 9 ^ 2 * 5 ∧ a 3 * 243 = 4 * 9 ^ 3 * 37 ∧ a 4 * 729 = 4 * 9 ^ 4 * 91 ∧
    a 5 * 6561 = 4 * 9 ^ 5 * 671 ∧ a 6 * 19683 = 4 * 9 ^ 6 * 1649 := by
  rw [(a_n_pair 1).1, (a_n_pair 2).1, (a_n_pair 3).1, (a_n_pair 4).1, (a_n_pair 5).1, (a_n_pair 6).1]
  decide
end E34DigitRecurrence

#print axioms E34DigitRecurrence.card_step
#print axioms E34DigitRecurrence.nbr_step
#print axioms E34DigitRecurrence.a_rec
#print axioms E34DigitRecurrence.a_n_pair
#print axioms E34DigitRecurrence.a_values
#print axioms E34DigitRecurrence.lattice_cell_constants
#print axioms E34DigitRecurrence.step_iff
#print axioms E34DigitRecurrence.D3_eq

/-!
# GoodRunCount.lean -- the good-run count of the open chain (reviewer 3, 2026-12-20)

Scope: `AFFINE-DESIGN` (`SCOPES.md` §1): the open chain `openChainPerm m idx` and the arrangements obtained
from it by moving high values to the end, in every reading (`ODD-DESIGN` when read as `2v + 1`); the parity
identity is `ALL-AFFINE` (every permutation of even length, `A` even, `B` odd).  Claim `CNT-71`.  The theorem counts
runs, not distinct values; nothing here bounds `c`, `c_odd` or the best count of any reading.

Companion of `review/grad_review_2026-12-20/reviewer_3/BOOK_PROOF.md`.  Core Lean 4 only (no Mathlib), no `sorry`,
no `native_decide`, no new axioms.  Check with `lean -M 4000 GoodRunCount.lean` (Lean 4.37.0 and 4.37.1): no output
except the `#print axioms` lines at the end.

What this file proves, and what it does not:

* **Proved for all values (sections 1 and 4):** the arithmetic that turns the structural count of Theorem 1
  (singletons, the runs inside the core of each gap, one pair for each inner cut, the whole sequence) into the closed
  form `N = 2 Σ gᵢ² − 3m + 9j` (`count_closed_form`); the exact cost of one more cut (`cut_cost`); the value of a
  run in a reading `A·v + B` with `A` even and `B` odd has the parity of its length (`parity_value`); the exact
  parity-luck identity in integers (`parity_luck_identity`); the shift of a run by whole ranks (`shift_value`).
* **Proved by kernel evaluation (section 3), for the named primes only:** for the −2 open chain and the state
  `K = n − j` of the warp from the snake, the brute-force number of good runs equals `2 Σ gᵢ² − 3m + 9j`, for every
  `1 ≤ j < p/4` at `p = 5, 7, 13, 23, 29, 37, 47, 53, 61` (65 states).  Everything is computed inside Lean from the definitions of
  section 2: the order `(−2)^t mod p`, the state, its good runs and the gaps.
* **Not proved here:** Theorem 1 of `BOOK_PROOF.md` for every `m` (the combinatorial argument is on paper there,
  and is checked by `book_check.py`).
-/

namespace E34GoodRun

/-! ## 1. The arithmetic of the count -/

/-- Sum of a list. -/
def sumL : List Nat → Nat
  | [] => 0
  | g :: gs => g + sumL gs

/-- Sum of the squares. -/
def sumSq : List Nat → Nat
  | [] => 0
  | g :: gs => g * g + sumSq gs

/-- Runs with at least two symbols inside the cores of the gaps: a core has `2g − 2` symbols, so it holds
    `(2g − 2)(2g − 3)/2 = (g − 1)(2g − 3)` of them. -/
def sumCore : List Nat → Nat
  | [] => 0
  | g :: gs => (g - 1) * (2 * g - 3) + sumCore gs

/-- A block of `2g − 2` symbols has `(g − 1)(2g − 3)` sub-blocks with at least two symbols
    (written without division: twice that number is `(2g − 2)(2g − 3)`). -/
theorem core_blocks (g : Nat) : (2 * g - 2) * (2 * g - 3) = 2 * ((g - 1) * (2 * g - 3)) := by
  have h : 2 * g - 2 = 2 * (g - 1) := by omega
  rw [h, Nat.mul_assoc]

/-- One gap: `(g − 1)(2g − 3) + 5g = 2g² + 3` for `g ≥ 1` (natural-number subtraction). -/
theorem gap_term (g : Nat) (hg : 1 ≤ g) : (g - 1) * (2 * g - 3) + 5 * g = 2 * (g * g) + 3 := by
  match g, hg with
  | 1, _ => rfl
  | k + 2, _ =>
    have h1 : k + 2 - 1 = k + 1 := by omega
    have h2 : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
    rw [h1, h2]
    grind

/-- All gaps: `Σ (g − 1)(2g − 3) + 5 Σ g = 2 Σ g² + 3 · (number of gaps)`. -/
theorem sumCore_closed (gs : List Nat) (hpos : ∀ g ∈ gs, 1 ≤ g) :
    sumCore gs + 5 * sumL gs = 2 * sumSq gs + 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg : 1 ≤ g := hpos g (by simp)
    have ih' := ih (fun x hx => hpos x (by simp [hx]))
    have ht := gap_term g hg
    simp only [sumCore, sumL, sumSq, List.length_cons]
    omega

/-- **The closed form of Theorem 1.**  With `j ≥ 1` gaps `gs`, all of length at least one, that fill the `m − j`
    kept ranks, the structural count
    `2m` (singletons) `+ Σ (g − 1)(2g − 3)` (cores) `+ (j − 1)` (pairs across the inner cuts) `+ 1` (the whole)
    equals `2 Σ g² − 3m + 9j`; stated without subtraction as `N + 3m = 2 Σ g² + 9j`. -/
theorem count_closed_form (m j : Nat) (gs : List Nat) (hj : 1 ≤ j) (hpos : ∀ g ∈ gs, 1 ≤ g)
    (hlen : gs.length = j) (hsum : sumL gs + j = m) :
    (2 * m + sumCore gs + (j - 1) + 1) + 3 * m = 2 * sumSq gs + 9 * j := by
  have h := sumCore_closed gs hpos
  rw [hlen] at h
  omega

/-- **The cost of one more cut.**  A gap `g = a + 1 + b` cut into `a` and `b` lowers `2 Σ g²` by
    `4ab + 4a + 4b + 2`, and the count `2 Σ g² − 3m + 9j` by `4ab + 4(a + b) − 7` (the `9j` gains 9). -/
theorem cut_cost (a b : Nat) :
    2 * ((a + b + 1) * (a + b + 1)) + 7 = 2 * (a * a) + 2 * (b * b) + 9 + (4 * (a * b) + 4 * a + 4 * b) := by
  grind

/-! ## 2. The objects, computably -/

/-- Chain coordinate, shifted by one to stay in `Nat`: `H_t ↦ 2t`, `L_t ↦ 2t + 3`.  The chain
    `H₀ H₁ L₀ H₂ L₁ … H_{m−1} L_{m−2} L_{m−1}` lists the coordinates `0, 2, 3, …, 2m − 1, 2m + 1` in increasing
    order. -/
def xH (t : Nat) : Nat := 2 * t
def xL (t : Nat) : Nat := 2 * t + 3

/-- Position in the chain (0-based) of the symbol with shifted coordinate `x`. -/
def posOf (m x : Nat) : Nat := if x = 0 then 0 else if x = 2 * m + 1 then 2 * m - 1 else x - 1

/-- The rest of the open-chain layout after the high value of rank `prev`. -/
def layoutAux (m : Nat) : Nat → List Nat → List Nat
  | prev, [] => [posOf m (xL prev)]
  | prev, r :: rs => posOf m (xH r) :: posOf m (xL prev) :: layoutAux m r rs

/-- The state on the high order `ψ` (a list of chain ranks), as the list of the chain positions of its entries:
    `H ψ₀, H ψ₁, L ψ₀, H ψ₂, L ψ₁, …, H ψ_{m−1}, L ψ_{m−2}, L ψ_{m−1}`. -/
def stateW (m : Nat) : List Nat → List Nat
  | [] => []
  | r :: rs => posOf m (xH r) :: layoutAux m r rs

/-- Number of nonempty prefixes of the list that, appended to a window with maximum `mx`, minimum `mn` and `len`
    entries, give a window of consecutive chain positions (`max − min = size − 1`). -/
def prefCount : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, _ => 0
  | x :: xs, mx, mn, len =>
      (if max mx x - min mn x = len then 1 else 0) + prefCount xs (max mx x) (min mn x) (len + 1)

/-- Number of good runs: windows of the state whose chain positions are consecutive, i.e. whose values are the
    values of a run of the chain. -/
def goodCount : List Nat → Nat
  | [] => 0
  | x :: xs => 1 + prefCount xs x x 1 + goodCount xs

/-- The residues `r, (−2) r, (−2)² r, …` modulo `p` (`k` of them). -/
def orbit (p : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, r => r :: orbit p k ((p - 2) * r % p)

/-- The positions (counted from `i`) of the entries that satisfy `f`. -/
def ranksWhere (f : Nat → Bool) : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, i => if f x then i :: ranksWhere f xs (i + 1) else ranksWhere f xs (i + 1)

/-- The position (counted from `i`) of the first entry equal to `x`. -/
def rankOf (x : Nat) : List Nat → Nat → Nat
  | [], i => i
  | y :: ys, i => if y = x then i else rankOf x ys (i + 1)

/-- The chain ranks of the residues `j, j − 1, …, 1`. -/
def tailRanks (orb : List Nat) : Nat → List Nat
  | 0 => []
  | j + 1 => rankOf (j + 1) orb 0 :: tailRanks orb j

/-- The high order of the state `K = n − j` of the warp from the snake to the −2 open chain, in chain ranks: the
    residues above `j` in the chain's order, then the residues `j, j − 1, …, 1`. -/
def snakePsi (p j : Nat) : List Nat :=
  ranksWhere (fun x => decide (j < x)) (orbit p (p - 1) 1) 0 ++ tailRanks (orbit p (p - 1) 1) j

/-- The gaps after the cut at `prev`, for the later cuts `ts` (increasing) among `m` ranks. -/
def gapsAux (m : Nat) : Nat → List Nat → List Nat
  | prev, [] => [m - 1 - prev]
  | prev, t :: ts => (t - prev - 1) :: gapsAux m t ts

/-- The gaps between the places of the residues `1, …, j` in the order `(−2)^t mod p`. -/
def gapsOf (p j : Nat) : List Nat :=
  match ranksWhere (fun x => decide (x ≤ j)) (orbit p (p - 1) 1) 0 with
  | [] => []
  | t :: ts => gapsAux (p - 1) t ts

/-- `−2` is a primitive root modulo `p`: the residues `(−2)^t`, `t = 0 … p − 2`, are `1 … p − 1`, each once. -/
def neg2Primitive (p : Nat) : Bool :=
  (List.range (p - 1)).all (fun x => (ranksWhere (fun y => decide (y = x + 1)) (orbit p (p - 1) 1) 0).length == 1)

/-- The statement of Corollary 2 for one prime and one `j`: `N + 3m = 2 Σ g² + 9j`, and the gaps are `j` gaps of
    length at least one that fill the `m − j` kept ranks. -/
def corollary2 (p j : Nat) : Bool :=
  goodCount (stateW (p - 1) (snakePsi p j)) + 3 * (p - 1) == 2 * sumSq (gapsOf p j) + 9 * j
    && (gapsOf p j).length == j && sumL (gapsOf p j) + j == p - 1 && (gapsOf p j).all (fun g => decide (1 ≤ g))

/-- Corollary 2 for every `1 ≤ j ≤ jmax`. -/
def corollary2UpTo (p : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => corollary2 p (j + 1) && corollary2UpTo p j

/-! ## 3. Corollary 2 at small primes, by kernel evaluation (every `1 ≤ j < p/4`) -/

theorem neg2_primitive_small :
    neg2Primitive 5 = true ∧ neg2Primitive 7 = true ∧ neg2Primitive 13 = true ∧ neg2Primitive 23 = true ∧
    neg2Primitive 29 = true ∧ neg2Primitive 37 = true ∧ neg2Primitive 47 = true ∧ neg2Primitive 53 = true ∧
    neg2Primitive 61 = true := by decide +kernel

theorem corollary2_p5 : corollary2UpTo 5 1 = true := by decide +kernel
theorem corollary2_p7 : corollary2UpTo 7 1 = true := by decide +kernel
theorem corollary2_p13 : corollary2UpTo 13 3 = true := by decide +kernel
theorem corollary2_p23 : corollary2UpTo 23 5 = true := by decide +kernel
theorem corollary2_p29 : corollary2UpTo 29 7 = true := by decide +kernel
theorem corollary2_p37 : corollary2UpTo 37 9 = true := by decide +kernel
theorem corollary2_p47 : corollary2UpTo 47 11 = true := by decide +kernel
theorem corollary2_p53 : corollary2UpTo 53 13 = true := by decide +kernel
theorem corollary2_p61 : corollary2UpTo 61 15 = true := by decide +kernel

/-- The first values, as numbers: `p = 13` (`m = 12`): `N = 2m² − 7m + 11 = 215` at `j = 1` and
    `N = m² − 7m + 26 = 86` at `j = 2`. -/
theorem good_runs_p13 :
    goodCount (stateW 12 (snakePsi 13 1)) = 215 ∧ goodCount (stateW 12 (snakePsi 13 2)) = 86 := by decide +kernel

/-- The hypothesis `j < p/4` cannot be dropped: at `p = 13`, `j = 4` the count is not `2 Σ g² − 3m + 9j`. -/
theorem corollary2_fails_p13_j4 : corollary2 13 4 = false := by decide +kernel

/-! ## 4. The parity-luck identity (REVIEW.md item 2; BOOK_PROOF.md section 8) -/

/-- In a reading `A·v + B` with `A = 2a` even and `B = 2b + 1` odd, the value `A·s + B·l` of a run with sum `s`
    and length `l` has the parity of `l`. -/
theorem parity_value (a b s l : Nat) : (2 * a * s + (2 * b + 1) * l) % 2 = l % 2 := by
  have h : 2 * a * s + (2 * b + 1) * l = 2 * (a * s + b * l) + l := by grind
  rw [h]; omega

/-- **Parity luck, in integers.**  `R₀, R₁`: the runs of even and odd length; `D₀, D₁`: their distinct values;
    `Loss = R − D`; `Nc₀ = Nc₁`: the even and odd integers in `1 … T` (`T` even); `M = Nc − D`: the missing values.
    Then `M₀ − M₁ = Loss₀ − Loss₁ + (R₁ − R₀)`, written without subtraction.  With `R₁ − R₀ = n/2` (`n` even) this
    is `n² · ℓ(2, 0) = Loss₀ − Loss₁ + n/2`. -/
theorem parity_luck_identity (R0 R1 D0 D1 L0 L1 M0 M1 Nc0 Nc1 : Nat)
    (hL0 : D0 + L0 = R0) (hL1 : D1 + L1 = R1) (hM0 : D0 + M0 = Nc0) (hM1 : D1 + M1 = Nc1) (hT : Nc0 = Nc1) :
    M0 + L1 + R0 = M1 + L0 + R1 := by omega

/-- The runs of even and of odd length of a sequence of `n = 2h` entries: `R₀ = h²`, `R₁ = h² + h`
    (their sum is `n(n + 1)/2`, their difference `n/2`). -/
theorem run_counts_even (h : Nat) : h * h + (h * h + h) = (2 * h) * (2 * h + 1) / 2 := by
  have e : (2 * h) * (2 * h + 1) = 2 * (h * h + (h * h + h)) := by grind
  rw [e]; omega

/-! ## 5. The shift of a run that skips whole ranks (BOOK_PROOF.md, Corollary 6) -/

/-- A run with sum `s` and `l` entries, enlarged by `k` whole ranks (each adds `n + 1` to the sum and two entries),
    gains `k·(A(n + 1) + 2B)` in the reading `A·v + B`. -/
theorem shift_value (A B n s l k : Nat) :
    A * (s + k * (n + 1)) + B * (l + 2 * k) = (A * s + B * l) + k * (A * (n + 1) + 2 * B) := by
  grind

/-- In the reading `2v + 1` with `n = 2(p − 1)` the shift of one rank is `4p`. -/
theorem shift_odd_reading (p : Nat) (hp : 1 ≤ p) : 2 * (2 * (p - 1) + 1) + 2 * 1 = 4 * p := by omega

end E34GoodRun

#print axioms E34GoodRun.count_closed_form
#print axioms E34GoodRun.cut_cost
#print axioms E34GoodRun.corollary2_p61
#print axioms E34GoodRun.corollary2_fails_p13_j4
#print axioms E34GoodRun.parity_luck_identity
#print axioms E34GoodRun.shift_value

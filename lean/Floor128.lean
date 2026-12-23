/-
  Erdős #34: a relaxation floor.  C_perm_cont := sup over Konieczny's class P of
      c(f) = ∫₀^{1/2} min(1, ∫ f(x) f(x+s) dx) ds
  is at least 437134/10^6 = 0.437134.  Hence no upper bound obtained from this continuum relaxation
  (in particular no kernel bound of the paper's type) can be smaller than 437134/10^6.

  Witness: a step density on N = 128 equal cells of [0, 1/2], cell masses m_j / Q with Q = 2^40.  It is the prefix
  density of the 12-piece profile of `synthesis/barrier12_0437255.json` (Φ0 = 0.4372547), averaged over the cells,
  mixed with 10⁻⁶ of the uniform density and rounded to integers (`synthesis/floor_cert.py`).

  Kernel-checked here by `decide` (Init only, no Mathlib, no sorry, no native_decide):
    mass_ok     Σ m_j = Q
    classP_ok   for r = 1..N:  N · (sum of the r largest m_j)² ≤ r · Q²
    value_ok    1000000 · T ≥ 437134 · 4 N Q²,  T = Σ_{k<N} (u_k + u_{k+1}),  u_k = min(2N a_k, Q²),
                a_k = Σ_j m_j m_{j+k},  u_N = 0
  The two calculus facts linking these checks to the continuum are the fields of `FloorBridge` (no axioms):
    (F1) a step density on equal cells lies in P iff the r heaviest cells satisfy the bound (convexity between
         breakpoints), which squared is the check above;
    (F2) its autocorrelation is linear between the grid points s = k/(2N) with value 2N a_k / Q², and 0 at s = 1/2;
         min(1, ·) of a linear function is concave, so the trapezoid rule is a lower bound: c(f) ≥ T / (4 N Q²).
-/

set_option maxRecDepth 200000

namespace E34Floor

def N : Nat := 128
def Q : Nat := 1099511627776

def masses : List Nat := [
  61661421877, 27736032031, 24195909914, 19556983342, 16865270186, 15050164125, 13789034532, 13205459348,
  12323443808, 11597606751, 10986666414, 10463172462, 10000868738, 9535284691, 9116490002, 8748462010,
  8421704347, 8129035848, 7864911741, 7624973311, 7405740373, 7204395920, 6955411715, 4509420309,
  4534488926, 4559980334, 4585906550, 4612280080, 4639113935, 4666421664, 4694217381, 4722515795,
  4751332244, 4780682730, 4810583953, 4841053355, 4872109163, 4903770430, 4936057089, 4968990005,
  5002591028, 5071712539, 5188090923, 5230108604, 5273164017, 5317300596, 5362564360, 5409004121,
  5456671699, 5505622173, 5555914141, 5607610018, 5660776365, 5715484242, 5771809616, 5829833798,
  5889643940, 5951333585, 6015003283, 6080761278, 6629756316, 7487208895, 7269290478, 7069360014,
  6885071106, 6714484733, 6555982587, 6408201930, 6269985935, 6140345324, 6018428409, 5903497419,
  5794909629, 5692102174, 5594579727, 5287046418, 4944354584, 4918681015, 4893403271, 4868511284,
  4843995343, 4819846072, 4796054422, 4772611652, 4749509319, 4726739261, 4704293590, 4682164674,
  4660345134, 4638827828, 4617605841, 4596672479, 4576021260, 4555645900, 4535540314, 4515698600,
  4496115036, 5107205123, 5887813406, 6022321715, 6166492787, 6321542116, 6488910676, 6670321732,
  6867856185, 7084054072, 7322053654, 7585785759, 7880251354, 8211928081, 8384084926, 8387865884,
  8638056278, 8912066740, 9213935512, 9548729692, 9922908990, 10344860240, 10825706329, 11380573438,
  12030659257, 12806779600, 14045600209, 15637148632, 17657308055, 20749552140, 28171138449, 74882861017]

def sumL : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumL xs

/-- insert into a list sorted in decreasing order -/
def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if Nat.ble y x then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

/-- for r = 1, 2, …: n · (prefix sum of the sorted masses)² ≤ r · q² -/
def checkTop (n q : Nat) : Nat → Nat → List Nat → Bool
  | _, _, [] => true
  | r, pre, x :: xs => Nat.ble (n * ((pre + x) * (pre + x))) ((r + 1) * (q * q)) && checkTop n q (r + 1) (pre + x) xs

def dot : List Nat → List Nat → Nat
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

/-- a_k = Σ_j m_j m_(j+k) for k = 0, 1, …, length − 1 -/
def autoc (m : List Nat) : List Nat → List Nat
  | [] => []
  | l@(_ :: t) => dot m l :: autoc m t

def capSum (cap twoN : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => Nat.min (twoN * a) cap + capSum cap twoN as

def headCap (cap twoN : Nat) : List Nat → Nat
  | [] => 0
  | a :: _ => Nat.min (twoN * a) cap

/-- T = Σ_(k<N) (u_k + u_(k+1)) = 2 Σ_(k<N) u_k − u_0, since u_N = 0 -/
def trapT (m : List Nat) (n q : Nat) : Nat :=
  2 * capSum (q * q) (2 * n) (autoc m m) - headCap (q * q) (2 * n) (autoc m m)

theorem len_ok : masses.length = N := by decide +kernel
theorem mass_ok : sumL masses = Q := by decide +kernel
theorem classP_ok : checkTop N Q 0 0 (sortDesc masses) = true := by decide +kernel
theorem value_ok : 437134 * (4 * N * (Q * Q)) ≤ trapT masses N Q * 1000000 := by decide +kernel

/-- The continuum facts, as an explicit parameter (cf. the paper's `AnalyticBridge`).
    `R` is the reals with its order, `ofRat a b` = a / b, `Density` the L¹ densities on [0, 1/2],
    `inP` Konieczny's class P, `cVal f` = ∫₀^(1/2) min(1, ∫ f(x) f(x+s) dx) ds, and `step m q n` the density equal to
    (m_j / q) · 2n on the j-th of n equal cells of [0, 1/2]. -/
structure FloorBridge where
  R : Type
  le : R → R → Prop
  le_trans : ∀ a b c, le a b → le b c → le a c
  ofRat : Nat → Nat → R
  ofRat_mono : ∀ p q a b, 0 < q → 0 < b → p * b ≤ a * q → le (ofRat p q) (ofRat a b)
  Density : Type
  inP : Density → Prop
  cVal : Density → R
  step : List Nat → Nat → Nat → Density
  /-- (F1) -/
  step_inP : ∀ m q n, m.length = n → 0 < q → sumL m = q → checkTop n q 0 0 (sortDesc m) = true →
    inP (step m q n)
  /-- (F2) -/
  step_value : ∀ m q n, m.length = n → 0 < n → 0 < q →
    le (ofRat (trapT m n q) (4 * n * (q * q))) (cVal (step m q n))

theorem Q_pos : 0 < Q := by decide
theorem N_pos : 0 < N := by decide

/-- There is a density in Konieczny's class P with c(f) ≥ 437134/10^6. -/
theorem relaxation_floor (B : FloorBridge) :
    ∃ f, B.inP f ∧ B.le (B.ofRat 437134 1000000) (B.cVal f) :=
  ⟨B.step masses Q N, B.step_inP _ _ _ len_ok Q_pos mass_ok classP_ok,
   B.le_trans _ _ _
     (B.ofRat_mono _ _ _ _ (by decide) (by decide) value_ok)
     (B.step_value _ _ _ len_ok N_pos Q_pos)⟩

/-- No upper bound U on c(f) valid for all of P can be smaller than 437134/10^6. -/
theorem no_relaxation_bound_below (B : FloorBridge) (U : B.R) (hU : ∀ f, B.inP f → B.le (B.cVal f) U) :
    B.le (B.ofRat 437134 1000000) U :=
  match relaxation_floor B with
  | ⟨f, hf, hv⟩ => B.le_trans _ _ _ hv (hU f hf)

end E34Floor

#print axioms E34Floor.relaxation_floor
#print axioms E34Floor.no_relaxation_bound_below

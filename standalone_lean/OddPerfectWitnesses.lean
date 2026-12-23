/-
OddPerfectWitnesses.lean — kernel-checked witnesses for the odd variant at small n.

Standalone Lean 4 (no imports beyond the prelude; no Mathlib; no `sorry`, no `native_decide`, no axioms declared).
Compile with:  lean OddPerfectWitnesses.lean

For a list `w` of positive integers (an arrangement `π(1), …, π(n)`), the odd variant uses the values `2·π(i)+1`.
`runSums l` lists the sums of all non-empty runs of consecutive entries of `l`, and `distinctCount` counts the
distinct values in a list.  For each `n` from 13 to 20 the file proves, for one explicit arrangement `w` of
`1, …, n`, that all `n(n+1)/2` run sums of the odd values are distinct; for `n = 21` it proves that one explicit
arrangement has exactly 230 distinct run sums out of 231.

What this file does NOT prove: that no arrangement of `1, …, 21` has all 231 run sums distinct.  That statement
rests on an exhaustive computer search (see the paper, Appendix C).
-/

/-- Sums of the non-empty prefixes of `l`, each increased by `acc`. -/
def prefixSums : Nat → List Nat → List Nat
  | _, [] => []
  | acc, a :: t => (acc + a) :: prefixSums (acc + a) t

/-- Sums of all non-empty runs of consecutive entries. -/
def runSums : List Nat → List Nat
  | [] => []
  | a :: t => prefixSums 0 (a :: t) ++ runSums t

/-- Number of distinct values in a list. -/
def distinctCount : List Nat → Nat
  | [] => 0
  | a :: t => (if t.contains a then 0 else 1) + distinctCount t

/-- `w` is an arrangement of `1, …, n`: it has length `n` and contains each of `1, …, n`. -/
def isArrangement (n : Nat) (w : List Nat) : Bool :=
  w.length == n && (List.range n).all (fun k => w.contains (k + 1))

/-- The odd values `2·π(i)+1`. -/
def oddValues (w : List Nat) : List Nat := w.map (fun v => 2 * v + 1)

/-- All run sums of the odd values of an arrangement of `1, …, n` are distinct. -/
def isPerfect (n : Nat) (w : List Nat) : Bool :=
  isArrangement n w && distinctCount (runSums (oddValues w)) == n * (n + 1) / 2

-- sanity checks of the definitions on a tiny case: the arrangement 1, 2 has odd values 3, 5 and run sums 3, 8, 5
example : runSums (oddValues [1, 2]) = [3, 8, 5] := by decide
example : isPerfect 2 [1, 2] = true := by decide
example : distinctCount [4, 7, 4, 9] = 3 := by decide

set_option maxRecDepth 100000 in
/-- Number of runs: a list of length `n` has `n(n+1)/2` run sums (checked here for the lengths used below). -/
theorem runSums_length_21 : (runSums (oddValues (List.range 21))).length = 231 := by decide

def w13 : List Nat := [1, 2, 10, 3, 13, 6, 12, 11, 9, 5, 4, 7, 8]

set_option maxRecDepth 100000 in
/-- An arrangement of `1, …, 13` whose 91 run sums in the odd variant are all distinct. -/
theorem perfect_13 : isPerfect 13 w13 = true := by decide

def w14 : List Nat := [1, 2, 11, 3, 5, 10, 14, 12, 13, 8, 9, 7, 4, 6]

set_option maxRecDepth 100000 in
/-- An arrangement of `1, …, 14` whose 105 run sums in the odd variant are all distinct. -/
theorem perfect_14 : isPerfect 14 w14 = true := by decide

def w15 : List Nat := [1, 2, 12, 4, 11, 14, 13, 9, 15, 6, 3, 8, 10, 7, 5]

set_option maxRecDepth 100000 in
/-- An arrangement of `1, …, 15` whose 120 run sums in the odd variant are all distinct. -/
theorem perfect_15 : isPerfect 15 w15 = true := by decide

def w16 : List Nat := [1, 2, 13, 9, 12, 7, 6, 14, 16, 15, 10, 8, 4, 5, 11, 3]

set_option maxRecDepth 100000 in
/-- An arrangement of `1, …, 16` whose 136 run sums in the odd variant are all distinct. -/
theorem perfect_16 : isPerfect 16 w16 = true := by decide

def w17 : List Nat := [1, 2, 14, 4, 13, 10, 17, 11, 15, 6, 5, 8, 16, 9, 3, 12, 7]

set_option maxRecDepth 100000 in
/-- An arrangement of `1, …, 17` whose 153 run sums in the odd variant are all distinct. -/
theorem perfect_17 : isPerfect 17 w17 = true := by decide

def w18 : List Nat := [1, 5, 13, 14, 9, 4, 11, 15, 7, 12, 16, 17, 8, 3, 18, 2, 6, 10]

set_option maxRecDepth 100000 in
/-- An arrangement of `1, …, 18` whose 171 run sums in the odd variant are all distinct. -/
theorem perfect_18 : isPerfect 18 w18 = true := by decide

def w19 : List Nat := [1, 9, 13, 7, 18, 10, 5, 16, 19, 17, 6, 11, 8, 3, 15, 12, 14, 2, 4]

set_option maxRecDepth 100000 in
/-- An arrangement of `1, …, 19` whose 190 run sums in the odd variant are all distinct. -/
theorem perfect_19 : isPerfect 19 w19 = true := by decide

def w20 : List Nat := [3, 5, 15, 9, 16, 2, 14, 12, 18, 4, 19, 20, 17, 10, 11, 1, 13, 6, 7, 8]

set_option maxRecDepth 100000 in
/-- An arrangement of `1, …, 20` whose 210 run sums in the odd variant are all distinct. -/
theorem perfect_20 : isPerfect 20 w20 = true := by decide

def w21 : List Nat := [1, 2, 18, 4, 8, 13, 12, 6, 17, 10, 20, 9, 7, 21, 15, 16, 19, 5, 14, 3, 11]

set_option maxRecDepth 100000 in
/-- An arrangement of `1, …, 21` with exactly 230 distinct run sums in the odd variant (231 runs). -/
theorem near_perfect_21 :
    isArrangement 21 w21 = true ∧ distinctCount (runSums (oddValues w21)) = 230 := by decide

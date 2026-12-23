/-
SplitLevels.lean — what a split (v ↦ 2v + 1, r times: v ↦ 2^r v + 2^r − 1) does to a collision of two runs.

Core Lean 4 only (no Mathlib).  Compile with:  lean SplitLevels.lean

A run of L values with sum s in #34 has sum 2^r s + (2^r − 1) L at level r (`level_run`).

Proved here:
  * `same_length`        two runs of one length share a sum at level r exactly when they share it in #34:
                         such a collision is never removed and never created by a split
  * `lengths_mod`        two runs that share a sum at level r have lengths congruent modulo 2^r
  * `full_depth`         once 2^r exceeds both lengths, sharing a sum at level r means equal lengths and equal
                         #34 sums: at full depth only the equal-length collisions are left
  * `runs_same_length`, `runs_lengths_mod`   the same for runs of an arrangement
  * `not_monotone`       the count is not monotone along the chain: 2 1 3 5 9 4 8 7 6 10 has 45 distinct run
                         sums and its image under v ↦ 2v + 1 has 44 (the example of FAM-31), by evaluation
  * `ooe_resonance`      with pair sums h and 3h in two consecutive steps, a run of 3t pairs of the first step,
                         k pairs of the second and a further x has the sum of k + t pairs of the second and x

So the count at level r is at most the count with only equal-length collisions (METH-62), with equality once
2^r > n, and it need not rise from one level to the next.
-/

namespace SplitLevels

/-- The value v at level r. -/
def lv (r v : Nat) : Nat := 2 ^ r * v + (2 ^ r - 1)

/-- The sum of f over the L places s, s+1, …, s+L−1. -/
def run (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => run f s L + f (s + L)

theorem level_run (r : Nat) (f : Nat → Nat) (s L : Nat) :
    run (fun i => lv r (f i)) s L = 2 ^ r * run f s L + (2 ^ r - 1) * L := by
  induction L with
  | zero => simp [run]
  | succ L ih =>
    have e : run (fun i => lv r (f i)) s (L + 1) = run (fun i => lv r (f i)) s L + lv r (f (s + L)) := rfl
    rw [e, ih]
    simp only [run, lv, Nat.mul_add, Nat.mul_one]
    omega

theorem same_length (r s s' L : Nat) :
    2 ^ r * s + (2 ^ r - 1) * L = 2 ^ r * s' + (2 ^ r - 1) * L ↔ s = s' := by
  have hp : 0 < 2 ^ r := Nat.two_pow_pos r
  constructor
  · intro h; exact Nat.eq_of_mul_eq_mul_left hp (by omega)
  · intro h; rw [h]

theorem lengths_mod (r s s' L L' : Nat)
    (h : 2 ^ r * s + (2 ^ r - 1) * L = 2 ^ r * s' + (2 ^ r - 1) * L') : L % 2 ^ r = L' % 2 ^ r := by
  have hp : 0 < 2 ^ r := Nat.two_pow_pos r
  have e1 : (2 ^ r - 1) * L + L = 2 ^ r * L := by
    have : (2 ^ r - 1 + 1) * L = 2 ^ r * L := by rw [Nat.sub_add_cancel hp]
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have e2 : (2 ^ r - 1) * L' + L' = 2 ^ r * L' := by
    have : (2 ^ r - 1 + 1) * L' = 2 ^ r * L' := by rw [Nat.sub_add_cancel hp]
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have key : 2 ^ r * (s + L) + L' = 2 ^ r * (s' + L') + L := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  have a : (2 ^ r * (s + L) + L') % 2 ^ r = L' % 2 ^ r := Nat.mul_add_mod _ _ _
  have b : (2 ^ r * (s' + L') + L) % 2 ^ r = L % 2 ^ r := Nat.mul_add_mod _ _ _
  rw [key] at a
  rw [← a, b]

theorem full_depth (r s s' L L' : Nat) (hL : L < 2 ^ r) (hL' : L' < 2 ^ r)
    (h : 2 ^ r * s + (2 ^ r - 1) * L = 2 ^ r * s' + (2 ^ r - 1) * L') : L = L' ∧ s = s' := by
  have m := lengths_mod r s s' L L' h
  rw [Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hL'] at m
  subst m
  exact ⟨rfl, (same_length r s s' L).1 h⟩

/-- Runs of one length: they collide at level r exactly when they collide in #34. -/
theorem runs_same_length (r : Nat) (f : Nat → Nat) (s₁ s₂ L : Nat) :
    run (fun i => lv r (f i)) s₁ L = run (fun i => lv r (f i)) s₂ L ↔ run f s₁ L = run f s₂ L := by
  rw [level_run, level_run]; exact same_length r _ _ L

/-- Runs that collide at level r have lengths congruent modulo 2^r. -/
theorem runs_lengths_mod (r : Nat) (f : Nat → Nat) (s₁ s₂ L₁ L₂ : Nat)
    (h : run (fun i => lv r (f i)) s₁ L₁ = run (fun i => lv r (f i)) s₂ L₂) : L₁ % 2 ^ r = L₂ % 2 ^ r := by
  rw [level_run, level_run] at h; exact lengths_mod r _ _ L₁ L₂ h

/-- At full depth only equal-length collisions of #34 are left. -/
theorem runs_full_depth (r : Nat) (f : Nat → Nat) (s₁ s₂ L₁ L₂ : Nat) (h₁ : L₁ < 2 ^ r) (h₂ : L₂ < 2 ^ r)
    (h : run (fun i => lv r (f i)) s₁ L₁ = run (fun i => lv r (f i)) s₂ L₂) :
    L₁ = L₂ ∧ run f s₁ L₁ = run f s₂ L₂ := by
  rw [level_run, level_run] at h; exact full_depth r _ _ L₁ L₂ h₁ h₂ h

/-! ### The count is not monotone along the chain -/

/-- All run sums of a list. -/
def sums (l : List Nat) : List Nat :=
  (List.range l.length).flatMap fun i => (List.range (l.length - i)).map fun d => ((l.drop i).take (d + 1)).sum

/-- The number of distinct run sums. -/
def count (l : List Nat) : Nat := (sums l).eraseDups.length

def ex : List Nat := [2, 1, 3, 5, 9, 4, 8, 7, 6, 10]

theorem not_monotone : count ex = 45 ∧ count (ex.map fun v => 2 * v + 1) = 44 := by decide

/-! ### Two odd steps with pair sums h and 3h -/

theorem ooe_resonance (h t k x : Nat) : (3 * t) * h + k * (3 * h) + x = (k + t) * (3 * h) + x := by
  grind

end SplitLevels

/-
  LowerBoundFamily.lean

  A named statement of the lower bound for the explicit family `piT8G360`.

  The module `erdos34_lower_127142465567_358318080000` ends with

      theorem erdos34_lower_bound_127142465567_358318080000 (n : Nat) :
          ∃ π : Nat → Nat, IsPerm n π ∧
            358318080000 * distinctSumCount n π + 100000000000000000000000000 * n
              ≥ 127142465567 * (n * n)

  whose proof begins `refine ⟨piT8G360 n, piT8G360_isPerm n, ?_⟩`.  So the
  inequality is proved there for `π = piT8G360 n`, but only the existential
  statement has a name.  This file states the inequality for `piT8G360 n`
  itself (`lower_bound_family`) and proves it by the same steps, in the same
  order, as lines 17868-17923 of that module.

  Lean 4.37.0, Init only (the only import is the module above).  No `sorry`,
  no `native_decide`, no new axiom.  The source module is not edited.

  What is taken from the source module and how.
    public, used by name:
      IsPerm, distinctSumCount, piT8G360, piT8G360_isPerm, tParam, tParam_le,
      n_lt_ntot_plus, trapTable, allTrapSums, allTrapsDisjoint,
      cert_traps_disjoint, cert_traps_corners, cert_weighted_area,
      length_le_distinctSumCount.
    private in the source, restated and reproved here (same proof text):
      sq_sub_le            (source line 17840)  -> `sq_sub_le'`
      trapTable_length_eq  (source line 17387)  -> `trapTable_length_eq'`
    private in the source, used through its internal name:
      allTrapSums_props    (source line 17759)  -> `allTrapSums_props'`
    Its proof rests on further private theorems of the source (profile_props,
    pop_le_len, nodup_append_disj, encode_inj, checkDisjointAfter_sound,
    weighted_area_step, profileTable_length_eq, and what they use: 183 private
    theorems in all, among them the kernel evaluations of the tables), so it
    is not reproved here.  A `private` theorem of a compiled module is stored
    in the .olean under the name `_private.<module>.0.<name>`.  That name
    cannot be typed as an identifier, so a macro below builds it (a macro of
    Init; `Lean` is not imported).  The statement of the lemma is written out
    in full in `allTrapSums_props'`, and Lean checks that the private theorem
    has exactly that statement.  Nothing else in this file uses a private
    name.
-/

import erdos34_lower_127142465567_358318080000

set_option autoImplicit false

namespace Erdos34LowerT8G360

/-- The internal name of the private theorem `allTrapSums_props` of the
    module `erdos34_lower_127142465567_358318080000` (its line 17759).
    The internal name contains the name under which the module was compiled.
    The build that this file was checked against compiled it from the path
    `src/lean/erdos34_lower_127142465567_358318080000.lean`, and the name is
    `_private.src.lean.erdos34_lower_127142465567_358318080000.0.Erdos34LowerT8G360.allTrapSums_props`. -/
local macro "allTrapSums_props_in_source" : term =>
  pure (Lean.mkIdent
    (Lean.Name.mkStr
      (Lean.Name.mkStr
        (Lean.Name.mkNum
          (Lean.Name.mkStr
            (Lean.Name.mkStr
              (Lean.Name.mkStr
                (Lean.Name.mkStr Lean.Name.anonymous "_private")
                "src")
              "lean")
            "erdos34_lower_127142465567_358318080000")
          0)
        "Erdos34LowerT8G360")
      "allTrapSums_props"))

/-- The same, for a build made inside the source directory, where the name is
    `_private.erdos34_lower_127142465567_358318080000.0.Erdos34LowerT8G360.allTrapSums_props`. -/
local macro "allTrapSums_props_in_source_alt" : term =>
  pure (Lean.mkIdent
    (Lean.Name.mkStr
      (Lean.Name.mkStr
        (Lean.Name.mkNum
          (Lean.Name.mkStr
            (Lean.Name.mkStr Lean.Name.anonymous "_private")
            "erdos34_lower_127142465567_358318080000")
          0)
        "Erdos34LowerT8G360")
      "allTrapSums_props"))

/-- Restatement of the source's private `allTrapSums_props`, word for word
    (source lines 17759-17768).  For a list of trapezoid specifications that
    is sorted, pairwise disjoint and passes the corner test: the sums listed
    are pairwise different, each is a sum of a run of `piT8G360 n`, and their
    number is bounded below by the weighted area. -/
theorem allTrapSums_props' (n : Nat) (hn : 57600 ≤ n) :
    ∀ ts : List TrapSpec,
      isSortedX0 ts = true →
      allTrapsDisjointLoop ts = true →
      ts.all trapCornersOk = true →
      (allTrapSums n ts).Nodup ∧
      (∀ s ∈ allTrapSums n ts, IsConsecSum n (piT8G360 n) s) ∧
      weightedAreaSum ts * (tParam n * tParam n) ≤
        2 * 466560000 * (allTrapSums n ts).length +
        ts.length * (230400 * 72752902963201000) * tParam n := by
  first
    | exact allTrapSums_props_in_source n hn
    | exact allTrapSums_props_in_source_alt n hn

set_option maxRecDepth 8000 in
/-- Copy of the source's private `trapTable_length_eq` (source lines 17386-17388). -/
theorem trapTable_length_eq' : trapTable.length = 3282 := by
  simp only [trapTable, List.length_append]; decide

/-- Copy of the source's private `sq_sub_le` (source lines 17840-17854). -/
theorem sq_sub_le' (n : Nat) (hle : 5529600 ≤ n) :
    n * n ≤ (n - 5529600) * (n - 5529600) + 11059200 * n := by
  have h3 : n * n = (n - 5529600 + 5529600) * (n - 5529600 + 5529600) := by rw [Nat.sub_add_cancel hle]
  rw [h3, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h4 : (n - 5529600) * 5529600 + 5529600 * 5529600 = n * 5529600 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have h5 : 5529600 * (n - 5529600) ≤ 5529600 * n := Nat.mul_le_mul_left 5529600 (Nat.sub_le n 5529600)
  have h6 : (n - 5529600) * (n - 5529600) + (n - 5529600) * 5529600 + (5529600 * (n - 5529600) + 5529600 * 5529600) =
      (n - 5529600) * (n - 5529600) + 5529600 * (n - 5529600) + ((n - 5529600) * 5529600 + 5529600 * 5529600) := by
    rw [Nat.add_assoc ((n - 5529600) * (n - 5529600)), Nat.add_left_comm ((n - 5529600) * 5529600), ← Nat.add_assoc]
  rw [h6, h4, Nat.mul_comm n 5529600]
  have h7 := Nat.add_le_add_right (Nat.add_le_add_left h5 ((n - 5529600) * (n - 5529600))) (5529600 * n)
  have h8 : (n - 5529600) * (n - 5529600) + 5529600 * n + 5529600 * n = (n - 5529600) * (n - 5529600) + 11059200 * n := by
    rw [Nat.add_assoc, ← Nat.add_mul]
  rw [h8] at h7; exact h7

/-- The family is a permutation of `1, …, n` for every `n`
    (the source's public theorem `piT8G360_isPerm`, line 7632). -/
theorem family_isPerm (n : Nat) : IsPerm n (piT8G360 n) :=
  piT8G360_isPerm n

/-- **The lower bound, stated for the explicit family.**  For every `n`,
    `358318080000 · |S(piT8G360 n)| + 10^26 · n ≥ 127142465567 · n²`.
    The proof is the body of the source's
    `erdos34_lower_bound_127142465567_358318080000` after its first line
    (source lines 17868-17923), with `allTrapSums_props`, `trapTable_length_eq`
    and `sq_sub_le` replaced by the three theorems above. -/
theorem lower_bound_family (n : Nat) :
    358318080000 * distinctSumCount n (piT8G360 n) + 100000000000000000000000000 * n ≥ 127142465567 * (n * n) := by
  by_cases hn : n < 5529600
  · have : 127142465567 * (n * n) ≤ 100000000000000000000000000 * n := by
      have h1 : 127142465567 * n ≤ 100000000000000000000000000 := by omega
      have h2 := Nat.mul_le_mul_right n h1
      calc 127142465567 * (n * n) = (127142465567 * n) * n := by rw [← Nat.mul_assoc]
        _ ≤ 100000000000000000000000000 * n := h2
    omega
  · have hn_ge : 57600 ≤ n := by omega
    have hdisj := cert_traps_disjoint
    unfold allTrapsDisjoint at hdisj
    simp only [Bool.and_eq_true] at hdisj
    have hmain := allTrapSums_props' n hn_ge trapTable hdisj.1 hdisj.2 cert_traps_corners
    have hS : (allTrapSums n trapTable).length ≤ distinctSumCount n (piT8G360 n) :=
      length_le_distinctSumCount hmain.1 hmain.2.1
    have hbd := hmain.2.2
    rw [cert_weighted_area, trapTable_length_eq'] at hbd
    have hnt_le : 11520 * tParam n ≤ n := tParam_le n
    have hnt_gt : n < 11520 * tParam n + 5529600 := n_lt_ntot_plus n hn_ge
    have hnm : n - 5529600 ≤ 11520 * tParam n := by omega
    have hsq : (n - 5529600) * (n - 5529600) ≤ (11520 * tParam n) * (11520 * tParam n) :=
      Nat.mul_le_mul hnm hnm
    have hmul_sq : (11520 * tParam n) * (11520 * tParam n) = 132710400 * (tParam n * tParam n) := by grind
    have hbd_n : 43940436099955200 * ((11520 * tParam n) * (11520 * tParam n)) ≤
        132710400 * (2 * 466560000 * (allTrapSums n trapTable).length +
          3282 * (230400 * 72752902963201000) * tParam n) := by
      rw [hmul_sq, ← Nat.mul_assoc, Nat.mul_comm 43940436099955200 132710400, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 132710400 hbd
    have hW_sub : 43940436099955200 * (n * n) ≤ 43940436099955200 * ((n - 5529600) * (n - 5529600)) + 43940436099955200 * (11059200 * n) := by
      have h1 := Nat.mul_le_mul_left 43940436099955200 (sq_sub_le' n (by omega))
      rw [Nat.mul_add] at h1; exact h1
    have hW_sq : 43940436099955200 * ((n - 5529600) * (n - 5529600)) ≤ 43940436099955200 * ((11520 * tParam n) * (11520 * tParam n)) :=
      Nat.mul_le_mul_left 43940436099955200 hsq
    have hS_mul : 132710400 * (2 * 466560000 * (allTrapSums n trapTable).length) ≤
        132710400 * (2 * 466560000) * distinctSumCount n (piT8G360 n) := by
      have := Nat.mul_le_mul_left (132710400 * (2 * 466560000)) hS
      grind
    have hlin_bound : 132710400 * (3282 * (230400 * 72752902963201000) * tParam n) + 43940436099955200 * (11059200 * n) ≤
        345600 * 100000000000000000000000000 * n := by
      have h1 : 132710400 * (3282 * (230400 * 72752902963201000) * tParam n) =
          (11520 * (3282 * (230400 * 72752902963201000))) * (11520 * tParam n) := by grind
      have h2 : (11520 * (3282 * (230400 * 72752902963201000))) * (11520 * tParam n) ≤
          (11520 * (3282 * (230400 * 72752902963201000))) * n :=
        Nat.mul_le_mul_left _ hnt_le
      grind
    have hcomb : 43940436099955200 * (n * n) ≤
        (132710400 * (2 * 466560000)) * distinctSumCount n (piT8G360 n) +
        (345600 * 100000000000000000000000000) * n := by
      omega
    have hdivW : 43940436099955200 = 345600 * 127142465567 := by decide
    have hdivS : 132710400 * (2 * 466560000) = 345600 * 358318080000 := by decide
    rw [hdivW, hdivS] at hcomb
    by_cases hgoal : 127142465567 * (n * n) ≤ 358318080000 * distinctSumCount n (piT8G360 n) + 100000000000000000000000000 * n
    · exact hgoal
    · have := Nat.mul_le_mul_left 345600
        (by omega : 358318080000 * distinctSumCount n (piT8G360 n) + 100000000000000000000000000 * n + 1 ≤ 127142465567 * (n * n))
      grind

/-- Both facts in one statement: the family is a permutation and satisfies the bound. -/
theorem lower_bound_family_perm (n : Nat) :
    IsPerm n (piT8G360 n) ∧
    358318080000 * distinctSumCount n (piT8G360 n) + 100000000000000000000000000 * n ≥ 127142465567 * (n * n) :=
  ⟨family_isPerm n, lower_bound_family n⟩

/-- The existential statement of the source follows from the two named
    statements above (a check that nothing was lost; not a new result). -/
theorem existential_from_family (n : Nat) :
    ∃ π : Nat → Nat,
      IsPerm n π ∧
      358318080000 * distinctSumCount n π + 100000000000000000000000000 * n ≥ 127142465567 * (n * n) :=
  ⟨piT8G360 n, family_isPerm n, lower_bound_family n⟩

end Erdos34LowerT8G360

-- What the compiler is asked to print.
#check @Erdos34LowerT8G360.lower_bound_family
#check @Erdos34LowerT8G360.family_isPerm
#check @Erdos34LowerT8G360.lower_bound_family_perm
#check @Erdos34LowerT8G360.allTrapSums_props'
#print Erdos34LowerT8G360.allTrapSums_props'
#print axioms Erdos34LowerT8G360.lower_bound_family
#print axioms Erdos34LowerT8G360.family_isPerm
#print axioms Erdos34LowerT8G360.lower_bound_family_perm
#print axioms Erdos34LowerT8G360.existential_from_family
#print axioms Erdos34LowerT8G360.allTrapSums_props'
#print axioms Erdos34LowerT8G360.trapTable_length_eq'
#print axioms Erdos34LowerT8G360.sq_sub_le'
#print axioms Erdos34LowerT8G360.erdos34_lower_bound_127142465567_358318080000

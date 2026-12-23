/-
DigitAdditiveDefect.lean — Core Lean 4 unification of the digit-additive construction
(`min_digit.py`, `digit_lanes.py`, `METH-43`, `BND-25`, `BND-30`, `FAM-141`) with the
`q`-colour atomic pairing, defect stability, and colour-variance framework
(`QColourAtomicDefect.lean`, `CNT-17`, `METH-99`) (2026-12-16).

Init-only (no Mathlib, no `sorry`, no `native_decide`). Imports `QColourAtomicDefect` so every
counting bound holds directly on `E34OE.distinctSumCount` and `E34QColourAtomicDefect.pairDefect`.

Build from `erdos34_research/lean_oe`:
  LEAN_PATH=. lean -o OEUpper.olean OEUpper.lean && \
  LEAN_PATH=. lean -o Layouts.olean Layouts.lean && \
  LEAN_PATH=. lean -o PairedSplitBounds.olean PairedSplitBounds.lean && \
  LEAN_PATH=. lean -o FiveThreeTuples.olean FiveThreeTuples.lean && \
  LEAN_PATH=. lean -o MomentChirality.olean MomentChirality.lean && \
  LEAN_PATH=. lean -o QColourMoment.olean QColourMoment.lean && \
  LEAN_PATH=. lean -o QColourAtomicDefect.olean QColourAtomicDefect.lean && \
  LEAN_PATH=. lean DigitAdditiveDefect.lean

Main results (`CNT-18`, `METH-100`, upgrading `METH-43`, `BND-25`, and `FAM-148` to Core Lean 4):
1. **Universal `q`-Colour Zero-Defect Divisor Heredity & `5:3` / Flat Pair-Sum Bounds (`ALL` & `PAIRED`):**
   - `zero_defect_divisor_heredity` (`ALL`): For EVERY sequence `π`, `1 ≤ d`, `d ∣ q`,
     `pairDefect q n π = 0 → pairDefect d n π = 0` (via explicit `AtomQ q → List (AtomQ d)` refinement).
   - `fixedParityZero_of_pairDefect_two_zero` (`ALL`): `pairDefect 2 n π = 0 → FixedParityZero n π` (`5:3`).
   - `pair_sum_n_zero_defect` (`PAIRED`): Every pair-sum-`2m` permutation (Phase 0 or Phase 1) has
     `pairDefect d (2m) π = 0` for EVERY divisor `d ∣ m` (`2 ≤ d`) and `8 · S ≤ 3(2m)² + 6(2m)` (`3/8`).
   - `flat_pair_sum_lower_bound` & `flat_pair_sum_sandwich` (`PAIRED`, machine-checking `FAM-148`):
     Every constant-pair-sum `2m + 1` permutation satisfies `m(m + 1) ≤ S(2m)` and hence the exact
     sandwich `n²/4 + n/2 ≤ S(n) ≤ n²/3 + 5n/4 + 2/3`.
2. **Mixed-Radix `digit_lanes` Unification (Scope `DESIGN`, `FAM-141` / `BND-30`):**
   - `digitLane_isPerm`: Exact `IsPerm (2 * B * M)` for ANY upper bijections `(V, Y)` and `M ≥ 2`.
   - `digitLane_zero_defect_and_divisors`: For EVERY divisor `d ∣ M` (`2 ≤ d`),
     `pairDefect d (2BM) = 0`, exact `AtomQ d` factorization, and `8d · S ≤ (3d + 1)(2BM)² + 4d(2BM)`
     (strictly `< REL-3 = 0.437241` for every `M ≥ 3`, tending to `3/8` as `M → ∞`). Whenever `M` is
     even (`2 ∣ M`), every `digit_lanes` permutation is strictly `5:3` (`FixedParityZero`).
   - `digitLane_full_tower`: When `(V, Y)` is pair-sum-`2B`, `pairDefect d = 0` for EVERY `d ∣ BM`
     and `S / n² ≤ 3/8 + 3/(4n)`.
3. **Base-`b` Digit-Additive Form (`min_digit`, `METH-43`, `BND-25`, Scope `DESIGN`):**
   - `minDigit_isPerm`: Exact `IsPerm (2 * b^k)` for every `b ≥ 2, k ≥ 1` and valid `(π, e)`.
   - `minDigit_prefix_F` & `minDigit_prefix_G`: Exact closed-form digit-additivity
     `F_k(j) = ∑_{i<k} b^i W_F(j_i)` and `G_k(j) = 1 + ∑_{i<k} b^i W_G(j_i)` with a single
     level-independent digit weight `W_F(d) = d(2b^k - b + 1) + ∑_{u<d}(π(u) + e(u))`.
   - `minDigit_defect_period_scale`: Exact `b^(k-1)` scaling of `pairDefect`, `keepOut`, and
     `purePairs` for every divisor `d ∣ b`.
   - `minDigit_keepOut_b_iff` & `minDigit_keepOut_pow_zero`: Exact `K_out(b) = 0` characterization,
     and `K_out(b^r) = 0` for ALL `1 ≤ r ≤ k` whenever `d* + ∑_{u<d*}(π(u) + e(u)) = d* · b`.
   - `minDigit_zero_defect_b_iff`: Exact IFF characterization of `pairDefect b (2 b^k) = 0`
     (phase-0 pairing before `d*`, phase-1 pairing after `d*`, giving exactly `b!` patterns) +
     automatic Divisor Heredity to every `d ∣ b`.
   - `minDigit_full_tower_zero_defect`: For both boundary cases `d* = b - 1` and `d* = 0`,
     `pairDefect d (2 b^k) = 0` for EVERY `d ∣ b^k` (`2 ≤ d`) and `8 · S ≤ 3(2 b^k)² + 6(2 b^k)`.
4. **First Machine-Checked Core Lean 4 Proof of `METH-43` & `BND-25` + `5:3` No-Quadratic-Floor:**
   - `minDigit_subquadratic_bound` & `minDigit_tablePairs_bound`:
     `S(2 b^k) ≤ (FF^k - 1)/2 + (GG^k - 1)/2 + GF^k + 2 b^k` from `k`-independent `(Int × Int)` tables.
   - Unified concrete corollaries for `b = 3` (`D_3 = 0`, `O(n^{1.8928})`), `PATTERNS[6]`
     (`D_2 = D_3 = D_6 = 0`, `5:3`, `O(n^{1.8394})`), `PATTERNS[7]` (`D_7 = 0`, `O(n^{1.8271})`),
     `PATTERNS[8]` (`D_2 = 0`, `5:3`, `D_4 = D_8 = n/8` satisfying `relaxation_q4`, `K_out(8^r) = 0`,
     `O(n^{1.8088})`), `PATTERNS[10]` (`D_2 = 0`, `5:3`, `K_out(10^r) = 0`, `O(n^{1.8062})`), and
     `PATTERNS[14]` (`K_out(14^r) = 0`, `O(n^{1.7913})`).
   - `five_three_no_quadratic_floor` (settling `FAM-148`'s open question): the `5:3` (`FixedParityZero`)
     class has NO positive quadratic floor — explicitly witnessed by `PATTERNS[10]` (`O(n^{1.8062})`),
     `PATTERNS[8]` (`O(n^{1.8088})`), `PATTERNS[6]` (`O(n^{1.8394})`), and every even-`M` `digit_lanes`.
-/

import QColourAtomicDefect

set_option autoImplicit false

open E34OE
open E34PairedSplit
open E34FiveThreeTuples
open E34QColourMoment
open E34QColourAtomicDefect

namespace E34DigitAdditiveDefect

/-! ## 1. Universal `q`-Colour Zero-Defect Divisor Heredity & Pair-Sum-`n` Tower (Scope `ALL`) -/

/-- Refine a single `q`-colour atom into `d`-colour atoms when `d ∣ q`. -/
def refineAtomQ (d : Nat) : AtomQ → List AtomQ
  | .keep x => [.keep x]
  | .pair x y => if x % d = 0 then [.keep x, .keep y] else [.pair x y]

/-- Refine a list of `q`-colour atoms into `d`-colour atoms. -/
def refineAtomsQ (d : Nat) (atoms : List AtomQ) : List AtomQ :=
  atoms.flatMap (refineAtomQ d)

theorem mod_eq_zero_of_dvd {d q x : Nat} (hdq : d ∣ q) (hx : x % q = 0) : x % d = 0 := by
  obtain ⟨k, rfl⟩ := hdq
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hx
  have hdvd : d ∣ x := ⟨k * m, by rw [hm, Nat.mul_assoc]⟩
  exact Nat.mod_eq_zero_of_dvd hdvd

theorem refineAtomQ_valid (q d : Nat) (hd : 1 ≤ d) (hdq : d ∣ q) (a : AtomQ) (ha : a.valid q) :
    ∀ b ∈ refineAtomQ d a, b.valid d := by
  cases a with
  | keep x =>
    intro b hb
    simp only [refineAtomQ, List.mem_singleton] at hb
    subst hb
    exact mod_eq_zero_of_dvd hdq ha
  | pair x y =>
    have hxy : (x + y) % d = 0 := mod_eq_zero_of_dvd hdq ha.2.2
    by_cases hx : x % d = 0
    · intro b hb
      simp [refineAtomQ, hx] at hb
      rcases hb with rfl | rfl
      · exact hx
      · exact (mod_add_eq_zero_iff d x y hd hx).mp hxy
    · intro b hb
      simp only [refineAtomQ, hx, ↓reduceIte, List.mem_singleton] at hb
      subst hb
      refine ⟨hx, ?_, hxy⟩
      intro hy
      have hcomm : (y + x) % d = 0 := by rw [Nat.add_comm]; exact hxy
      exact hx ((mod_add_eq_zero_iff d y x hd hy).mp hcomm)

theorem refineAtomQ_flatten (d : Nat) (a : AtomQ) :
    atomsQFlatten (refineAtomQ d a) = a.toList := by
  cases a with
  | keep x => simp [refineAtomQ, atomsQFlatten, AtomQ.toList]
  | pair x y =>
    by_cases hx : x % d = 0
    · simp [refineAtomQ, hx, atomsQFlatten, AtomQ.toList]
    · simp [refineAtomQ, hx, atomsQFlatten, AtomQ.toList]

theorem atomsQFlatten_append (l1 l2 : List AtomQ) :
    atomsQFlatten (l1 ++ l2) = atomsQFlatten l1 ++ atomsQFlatten l2 := by
  induction l1 with
  | nil => simp [atomsQFlatten]
  | cons a as ih => simp [atomsQFlatten, ih, List.append_assoc]

theorem refineAtomsQ_flatten (d : Nat) (atoms : List AtomQ) :
    atomsQFlatten (refineAtomsQ d atoms) = atomsQFlatten atoms := by
  induction atoms with
  | nil => simp [refineAtomsQ, atomsQFlatten]
  | cons a as ih =>
    simp only [refineAtomsQ, List.flatMap_cons]
    rw [atomsQFlatten_append, refineAtomQ_flatten, ← refineAtomsQ, ih]
    rfl

theorem refineAtomsQ_valid (q d : Nat) (hd : 1 ≤ d) (hdq : d ∣ q) (atoms : List AtomQ)
    (hval : ∀ a ∈ atoms, a.valid q) :
    ∀ b ∈ refineAtomsQ d atoms, b.valid d := by
  intro b hb
  simp only [refineAtomsQ, List.mem_flatMap] at hb
  obtain ⟨a, ha, hba⟩ := hb
  exact refineAtomQ_valid q d hd hdq a (hval a ha) b hba

/-- **Theorem 1a (Universal `q`-Colour Zero-Defect Divisor Heredity — Scope `ALL`).**
    For EVERY sequence `π`, length `n`, `1 ≤ d`, `d ∣ q` (`1 ≤ q`):
    `pairDefect q n π = 0 → pairDefect d n π = 0`. -/
theorem zero_defect_divisor_heredity (q d n : Nat) (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ∣ q)
    (π : Nat → Nat) (hdef : pairDefect q n π = 0) :
    pairDefect d n π = 0 := by
  obtain ⟨atoms, hval, hflat, _, _⟩ := zero_defect_atomic_decomp q hq n π hdef
  have hval' := refineAtomsQ_valid q d hd hdq atoms hval
  have hflat' : atomsQFlatten (refineAtomsQ d atoms) = sliceList π 0 n := by
    rw [refineAtomsQ_flatten, hflat]
  exact (atomic_decomp_zero_defect d hd n π (refineAtomsQ d atoms) hval' hflat').1

/-- **Corollary 1b (Divisor Heredity Ceiling & Atomic Decomposition — Scope `ALL`).**
    If `IsPerm (d * L) π` has `pairDefect q (d * L) π = 0` for any multiple `q` of `d ≥ 2`,
    then `π` simultaneously has `pairDefect d = 0`, exact `AtomQ d` factorization, and
    `8d · S ≤ (3d + 1)(dL)² + 4d(dL)`. -/
theorem zero_defect_divisor_cap_and_decomp (q d L : Nat) (hq : 1 ≤ q) (hd : 2 ≤ d) (hdq : d ∣ q)
    (π : Nat → Nat) (hp : IsPerm (d * L) π) (hdef : pairDefect q (d * L) π = 0) :
    pairDefect d (d * L) π = 0 ∧
    (∃ atoms : List AtomQ,
      (∀ a ∈ atoms, a.valid d) ∧
      atomsQFlatten atoms = sliceList π 0 (d * L) ∧
      countKeepAtoms atoms = L ∧
      2 * countPairAtoms atoms = (d - 1) * L) ∧
    8 * d * distinctSumCount (d * L) π ≤ (3 * d + 1) * (d * L) * (d * L) + 4 * d * (d * L) := by
  have hdef_d := zero_defect_divisor_heredity q d (d * L) hq (by omega) hdq π hdef
  have ⟨hdec, hcap⟩ := extreme_q_colour_cap_and_decomp d L hd π hp hdef_d
  exact ⟨hdef_d, hdec, hcap⟩

/-- Helper: construct valid `AtomQ m` list from a sequence of adjacent pairs summing to `0 mod m`. -/
def pairBlockAtoms (m : Nat) (π : Nat → Nat) (start : Nat) : Nat → List AtomQ
  | 0 => []
  | k + 1 =>
    let x := π start
    let y := π (start + 1)
    (if x % m = 0 then [.keep x, .keep y] else [.pair x y]) ++ pairBlockAtoms m π (start + 2) k

theorem pairBlockAtoms_flatten (m : Nat) (π : Nat → Nat) :
    ∀ k start, atomsQFlatten (pairBlockAtoms m π start k) = sliceList π start (2 * k)
  | 0, _ => by simp [pairBlockAtoms, atomsQFlatten, sliceList]
  | k + 1, start => by
    rw [pairBlockAtoms, atomsQFlatten_append, pairBlockAtoms_flatten m π k (start + 2)]
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, sliceList_succ_left, sliceList_succ_left]
    have hs : start + 1 + 1 = start + 2 := by omega
    rw [hs]
    by_cases hx : π start % m = 0
    · simp [hx, atomsQFlatten, AtomQ.toList]
    · simp [hx, atomsQFlatten, AtomQ.toList]

theorem pairBlockAtoms_valid (m : Nat) (hm : 1 ≤ m) (π : Nat → Nat) :
    ∀ k start, (∀ j, j < k → (π (start + 2 * j) + π (start + 2 * j + 1)) % m = 0) →
      ∀ a ∈ pairBlockAtoms m π start k, a.valid m
  | 0, _, _, _, ha => by simp [pairBlockAtoms] at ha
  | k + 1, start, hsum, a, ha => by
    rw [pairBlockAtoms, List.mem_append] at ha
    rcases ha with hhead | htail
    · have h0 := hsum 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      by_cases hx : π start % m = 0
      · simp [hx] at hhead
        rcases hhead with rfl | rfl
        · exact hx
        · exact (mod_add_eq_zero_iff m _ _ hm hx).mp h0
      · simp only [hx, ↓reduceIte, List.mem_singleton] at hhead
        subst hhead
        refine ⟨hx, ?_, h0⟩
        intro hy
        have hcomm : (π (start + 1) + π start) % m = 0 := by rw [Nat.add_comm]; exact h0
        exact hx ((mod_add_eq_zero_iff m _ _ hm hy).mp hcomm)
    · refine pairBlockAtoms_valid m hm π k (start + 2) (fun j hj => ?_) a htail
      have h1 := hsum (j + 1) (by omega)
      have e1 : start + 2 + 2 * j = start + 2 * (j + 1) := by omega
      rw [e1]
      exact h1

/-- Helper: `8 * S ≤ 3 * (2m)^2 + 6 * (2m)` follows directly from `extreme_q_colour_cap_and_decomp`
    at `q = m, L = 2` (for any `m ≥ 2` with `pairDefect m (2m) π = 0`). -/
theorem cap_3_8_of_zero_defect_half (m : Nat) (hm : 2 ≤ m) (π : Nat → Nat)
    (hp : IsPerm (2 * m) π) (hdef : pairDefect m (2 * m) π = 0) :
    8 * distinctSumCount (2 * m) π ≤ 3 * (2 * m) * (2 * m) + 6 * (2 * m) := by
  have heq : m * 2 = 2 * m := Nat.mul_comm m 2
  have hp' : IsPerm (m * 2) π := by rw [heq]; exact hp
  have hdef' : pairDefect m (m * 2) π = 0 := by rw [heq]; exact hdef
  have ⟨_, hcap⟩ := extreme_q_colour_cap_and_decomp m 2 hm π hp' hdef'
  rw [heq] at hcap
  -- `8 * m * S ≤ (3 * m + 1) * (2m) * (2m) + 4 * m * (2m) = m * (3 * (2m) * (2m) + 6 * (2m))`
  have hrhs : (3 * m + 1) * (2 * m) * (2 * m) + 4 * m * (2 * m) =
      m * (3 * (2 * m) * (2 * m) + 6 * (2 * m)) := by
    have e2m : 2 * m * (2 * m) = 4 * (m * m) := by
      calc 2 * m * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
        _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
    have e1 : (3 * m + 1) * (2 * m) * (2 * m) = 12 * (m * (m * m)) + 4 * (m * m) := by
      rw [Nat.mul_assoc (3 * m + 1), e2m, Nat.add_mul, Nat.one_mul]
      have ea : 3 * m * (4 * (m * m)) = 12 * (m * (m * m)) := by
        calc 3 * m * (4 * (m * m)) = 3 * (m * (4 * (m * m))) := Nat.mul_assoc _ _ _
          _ = 3 * (4 * (m * (m * m))) := by rw [Nat.mul_left_comm m 4]
          _ = 12 * (m * (m * m)) := by rw [← Nat.mul_assoc]
      rw [ea]
    have e2 : 4 * m * (2 * m) = 8 * (m * m) := by
      calc 4 * m * (2 * m) = 4 * (m * (2 * m)) := Nat.mul_assoc _ _ _
        _ = 4 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
        _ = 8 * (m * m) := by rw [← Nat.mul_assoc]
    have e3 : m * (3 * (2 * m) * (2 * m) + 6 * (2 * m)) = 12 * (m * (m * m)) + 12 * (m * m) := by
      rw [Nat.mul_add]
      have ea : m * (3 * (2 * m) * (2 * m)) = 12 * (m * (m * m)) := by
        rw [Nat.mul_assoc 3, e2m, ← Nat.mul_assoc 3 4, Nat.mul_left_comm m 12]
      have eb : m * (6 * (2 * m)) = 12 * (m * m) := by
        rw [← Nat.mul_assoc 6 2 m, Nat.mul_left_comm m 12 m]
      rw [ea, eb]
    rw [e1, e2, e3]; omega
  have hlhs : 8 * m * distinctSumCount (2 * m) π = m * (8 * distinctSumCount (2 * m) π) := by
    rw [Nat.mul_comm 8 m, Nat.mul_assoc]
  rw [hlhs, hrhs] at hcap
  exact Nat.le_of_mul_le_mul_left hcap (by omega)

/-- **Theorem 1c (Universal Pair-Sum-`2m` Zero-Defect Tower & `3/8` Cap — Scope `ALL` / `PAIRED`).**
    Any permutation `π` of `{1, …, 2m}` (`m ≥ 2`) whose pairs sum to `2m` (either Phase 0:
    `(π(2j), π(2j+1))` sum to `2m` with trailing `(m, 2m)`, or Phase 1: leading `m`,
    `(π(2j+1), π(2j+2))` sum to `2m`, trailing `2m`) satisfies:
    (1) `pairDefect m (2m) π = 0`;
    (2) `pairDefect d (2m) π = 0` for EVERY divisor `d ∣ m` (`2 ≤ d`);
    (3) `8 · S(2m, π) ≤ 3(2m)² + 6(2m)` (`S / n² ≤ 3/8 + 3/(4n)`). -/
theorem pair_sum_n_zero_defect (m : Nat) (hm : 2 ≤ m) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (hpair :
      ((∀ j, j < m - 1 → π (2 * j) + π (2 * j + 1) = 2 * m) ∧
        π (2 * m - 2) = m ∧ π (2 * m - 1) = 2 * m) ∨
      (π 0 = m ∧ (∀ j, j < m - 1 → π (2 * j + 1) + π (2 * j + 2) = 2 * m) ∧
        π (2 * m - 1) = 2 * m)) :
    pairDefect m (2 * m) π = 0 ∧
    (∀ d, 2 ≤ d → d ∣ m → pairDefect d (2 * m) π = 0) ∧
    8 * distinctSumCount (2 * m) π ≤ 3 * (2 * m) * (2 * m) + 6 * (2 * m) := by
  have hdef_m : pairDefect m (2 * m) π = 0 := by
    rcases hpair with ⟨hp0, hlast0, hlast1⟩ | ⟨hfirst, hp1, hlast1⟩
    · -- Phase 0: `m` pairs each summing to `0 mod m`!
      let atoms := pairBlockAtoms m π 0 m
      have hflat : atomsQFlatten atoms = sliceList π 0 (2 * m) :=
        pairBlockAtoms_flatten m π m 0
      have hval : ∀ a ∈ atoms, a.valid m := by
        apply pairBlockAtoms_valid m (by omega) π m 0
        intro j hj
        simp only [Nat.zero_add]
        by_cases hlt : j < m - 1
        · rw [hp0 j hlt]; exact Nat.mul_mod_left 2 m
        · have hjm : j = m - 1 := by omega
          have e1 : 2 * j = 2 * m - 2 := by omega
          have e2 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
          rw [e1, e2, hlast0, hlast1]
          have e3 : m + 2 * m = 3 * m := by omega
          rw [e3]; exact Nat.mul_mod_left 3 m
      exact (atomic_decomp_zero_defect m (by omega) (2 * m) π atoms hval hflat).1
    · -- Phase 1: `[keep m] ++ pairBlockAtoms m π 1 (m - 1) ++ [keep (2m)]`
      let atoms := [AtomQ.keep (π 0)] ++ pairBlockAtoms m π 1 (m - 1) ++ [AtomQ.keep (π (2 * m - 1))]
      have hflat : atomsQFlatten atoms = sliceList π 0 (2 * m) := by
        simp only [atoms, atomsQFlatten_append, atomsQFlatten, AtomQ.toList, List.append_nil,
          pairBlockAtoms_flatten, List.cons_append, List.nil_append]
        have h2m : 2 * m = (2 * (m - 1) + 1) + 1 := by omega
        have hrhs : sliceList π 0 (2 * m) = π 0 :: sliceList π 1 (2 * (m - 1) + 1) := by
          rw [h2m, sliceList_succ_left]
        rw [hrhs]
        congr 1
        unfold sliceList
        rw [List.range_succ, List.map_append, List.map_singleton]
        have he : 1 + 2 * (m - 1) = 2 * m - 1 := by omega
        rw [he]
      have hval : ∀ a ∈ atoms, a.valid m := by
        intro a ha
        simp only [atoms, List.mem_append, List.mem_singleton] at ha
        rcases ha with (rfl | hmid) | rfl
        · simp [AtomQ.valid, hfirst]
        · refine pairBlockAtoms_valid m (by omega) π (m - 1) 1 (fun j hj => ?_) a hmid
          have e1 : 1 + 2 * j = 2 * j + 1 := by omega
          have e2 : 2 * j + 1 + 1 = 2 * j + 2 := by omega
          rw [e1, e2, hp1 j hj]
          exact Nat.mul_mod_left 2 m
        · simp [AtomQ.valid, hlast1]
      exact (atomic_decomp_zero_defect m (by omega) (2 * m) π atoms hval hflat).1
  refine ⟨hdef_m, ?_, cap_3_8_of_zero_defect_half m hm π hp hdef_m⟩
  intro d hd hdm
  exact zero_defect_divisor_heredity m d (2 * m) (by omega) (by omega) hdm π hdef_m

/-! ## 2. Mixed-Radix `digit_lanes` (`FAM-141`, `BND-30`) Inside `QColourAtomicDefect` -/

/-- Mixed-radix `digit_lanes` sequence of length `2 * B * M` (`M = m + 1 ≥ 2`), matching
    `synthesis/digit_lanes.py`: for each upper index `u < B`, `M - 1` interior pairs
    `(1 + M * V u + i, 2 B M - 1 - M * V u - i)` followed by the boundary pair
    `((V u + 1) * M, Y u * M)`. -/
def digitLaneSeq (B M : Nat) (V Y : Nat → Nat) (idx : Nat) : Nat :=
  let p := idx / 2
  let u := p / M
  let i := p % M
  if idx % 2 = 0 then
    if i < M - 1 then 1 + M * V u + i else (V u + 1) * M
  else
    if i < M - 1 then 2 * B * M - 1 - M * V u - i else Y u * M

/-- Validity of the upper tables `(V, Y)` for `digitLaneSeq B M V Y`:
    `V` bijects `[0, B) → [0, B)` and `Y` bijects `[0, B) → [B + 1, 2B]`. -/
def ValidUpperVY (B : Nat) (V Y : Nat → Nat) : Prop :=
  (∀ u, u < B → V u < B) ∧
  (∀ u1 u2, u1 < B → u2 < B → V u1 = V u2 → u1 = u2) ∧
  (∀ v, v < B → ∃ u, u < B ∧ V u = v) ∧
  (∀ u, u < B → B + 1 ≤ Y u ∧ Y u ≤ 2 * B) ∧
  (∀ u1 u2, u1 < B → u2 < B → Y u1 = Y u2 → u1 = u2) ∧
  (∀ y, B + 1 ≤ y → y ≤ 2 * B → ∃ u, u < B ∧ Y u = y)

/-- **Theorem 2a (`digitLane_isPerm`):** For EVERY `B ≥ 1`, `M ≥ 2`, and valid upper bijections
    `(V, Y)`, `digitLaneSeq B M V Y` is a valid permutation of `{1, …, 2 * B * M}`. -/
theorem digitLane_isPerm (B M : Nat) (hB : 1 ≤ B) (hM : 2 ≤ M) (V Y : Nat → Nat)
    (hVY : ValidUpperVY B V Y) :
    IsPerm (2 * B * M) (digitLaneSeq B M V Y) := by
  obtain ⟨hV_lt, hV_inj, hV_surj, hY_rng, hY_inj, hY_surj⟩ := hVY
  have h2BM : 2 * B * M = 2 * (B * M) := Nat.mul_assoc 2 B M
  have hBM_pos : 0 < B * M := Nat.mul_pos (by omega) (by omega)
  have h1 : ∀ idx, idx < 2 * B * M →
      1 ≤ digitLaneSeq B M V Y idx ∧ digitLaneSeq B M V Y idx ≤ 2 * B * M := by
    intro idx hidx
    have hp_lt : idx / 2 < B * M := by omega
    have hu_lt : (idx / 2) / M < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr hp_lt
    have hi_lt : (idx / 2) % M < M := Nat.mod_lt _ (by omega)
    have hVu : V ((idx / 2) / M) < B := hV_lt _ hu_lt
    have hYu := hY_rng _ hu_lt
    have hM_mul_le : M * (V ((idx / 2) / M) + 1) ≤ B * M := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right M (by omega)
    unfold digitLaneSeq
    dsimp only
    by_cases hev : idx % 2 = 0
    · simp only [hev, ↓reduceIte]
      by_cases hi : (idx / 2) % M < M - 1
      · simp only [hi, ↓reduceIte]
        have hle : 1 + M * V ((idx / 2) / M) + (idx / 2) % M ≤ B * M := by
          have : M * V ((idx / 2) / M) + M = M * (V ((idx / 2) / M) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
        omega
      · simp only [hi, ↓reduceIte]
        have hpos : 1 ≤ (V ((idx / 2) / M) + 1) * M := by
          have : 1 * 2 ≤ (V ((idx / 2) / M) + 1) * M := Nat.mul_le_mul (by omega) hM
          omega
        have hle : (V ((idx / 2) / M) + 1) * M ≤ B * M := by
          rw [Nat.mul_comm] at hM_mul_le; exact hM_mul_le
        omega
    · simp only [hev, ↓reduceIte]
      by_cases hi : (idx / 2) % M < M - 1
      · simp only [hi, ↓reduceIte]
        have hle : 1 + M * V ((idx / 2) / M) + (idx / 2) % M < B * M := by
          have : M * V ((idx / 2) / M) + M = M * (V ((idx / 2) / M) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
        omega
      · simp only [hi, ↓reduceIte]
        have hlo : (B + 1) * M ≤ Y ((idx / 2) / M) * M := Nat.mul_le_mul_right M hYu.1
        have hhi : Y ((idx / 2) / M) * M ≤ 2 * B * M := Nat.mul_le_mul_right M hYu.2
        have hBM1 : 1 ≤ (B + 1) * M := by
          have : 2 * 2 ≤ (B + 1) * M := Nat.mul_le_mul (by omega) hM
          omega
        omega
  -- Also prove even indices land in `[1, B*M]` and odd indices land in `[B*M + 1, 2*B*M]`!
  have hsplit : ∀ idx, idx < 2 * B * M →
      (idx % 2 = 0 → digitLaneSeq B M V Y idx ≤ B * M) ∧
      (idx % 2 ≠ 0 → B * M < digitLaneSeq B M V Y idx) := by
    intro idx hidx
    have hp_lt : idx / 2 < B * M := by omega
    have hu_lt : (idx / 2) / M < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr hp_lt
    have hi_lt : (idx / 2) % M < M := Nat.mod_lt _ (by omega)
    have hVu : V ((idx / 2) / M) < B := hV_lt _ hu_lt
    have hYu := hY_rng _ hu_lt
    have hM_mul_le : M * (V ((idx / 2) / M) + 1) ≤ B * M := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by omega)
    constructor
    · intro hev
      unfold digitLaneSeq; dsimp only; simp only [hev, ↓reduceIte]
      by_cases hi : (idx / 2) % M < M - 1
      · simp only [hi, ↓reduceIte]
        have : M * V ((idx / 2) / M) + M = M * (V ((idx / 2) / M) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [hi, ↓reduceIte]
        rw [Nat.mul_comm] at hM_mul_le; exact hM_mul_le
    · intro hodd
      unfold digitLaneSeq; dsimp only; simp only [hodd, ↓reduceIte]
      by_cases hi : (idx / 2) % M < M - 1
      · simp only [hi, ↓reduceIte]
        have : M * V ((idx / 2) / M) + M = M * (V ((idx / 2) / M) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [hi, ↓reduceIte]
        have hlo : (B + 1) * M ≤ Y ((idx / 2) / M) * M := Nat.mul_le_mul_right M hYu.1
        have hBM_lt : B * M < (B + 1) * M := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
  have h2 : ∀ idx1 idx2, idx1 < 2 * B * M → idx2 < 2 * B * M →
      digitLaneSeq B M V Y idx1 = digitLaneSeq B M V Y idx2 → idx1 = idx2 := by
    intro idx1 idx2 h1lt h2lt heq
    have hpar : idx1 % 2 = idx2 % 2 := by
      by_cases e1 : idx1 % 2 = 0 <;> by_cases e2 : idx2 % 2 = 0
      · omega
      · have a1 := (hsplit idx1 h1lt).1 e1
        have a2 := (hsplit idx2 h2lt).2 e2
        omega
      · have a1 := (hsplit idx1 h1lt).2 e1
        have a2 := (hsplit idx2 h2lt).1 e2
        omega
      · omega
    have hu1 : (idx1 / 2) / M < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr (by omega)
    have hu2 : (idx2 / 2) / M < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr (by omega)
    have hi1 : (idx1 / 2) % M < M := Nat.mod_lt _ (by omega)
    have hi2 : (idx2 / 2) % M < M := Nat.mod_lt _ (by omega)
    have hp_eq : idx1 / 2 = idx2 / 2 := by
      unfold digitLaneSeq at heq; dsimp only at heq
      by_cases e1 : idx1 % 2 = 0
      · have e2 : idx2 % 2 = 0 := by omega
        simp only [e1, e2, ↓reduceIte] at heq
        by_cases c1 : (idx1 / 2) % M < M - 1 <;> by_cases c2 : (idx2 / 2) % M < M - 1
        · simp only [c1, c2, ↓reduceIte] at heq
          have hmod1 : (1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M) % M = 1 + (idx1 / 2) % M := by
            have e : 1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M =
                M * V ((idx1 / 2) / M) + (1 + (idx1 / 2) % M) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hmod2 : (1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M) % M = 1 + (idx2 / 2) % M := by
            have e : 1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M =
                M * V ((idx2 / 2) / M) + (1 + (idx2 / 2) % M) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hmeq : 1 + (idx1 / 2) % M = 1 + (idx2 / 2) % M := by
            rw [← hmod1, ← hmod2, heq]
          have hieq : (idx1 / 2) % M = (idx2 / 2) % M := by omega
          have hVeq : M * V ((idx1 / 2) / M) = M * V ((idx2 / 2) / M) := by omega
          have hVeq' : V ((idx1 / 2) / M) = V ((idx2 / 2) / M) :=
            Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hVeq
          have hueq : (idx1 / 2) / M = (idx2 / 2) / M := hV_inj _ _ hu1 hu2 hVeq'
          have d1 := Nat.div_add_mod (idx1 / 2) M
          have d2 := Nat.div_add_mod (idx2 / 2) M
          rw [hueq] at d1; omega
        · simp only [c1, c2, ↓reduceIte] at heq
          have hmod1 : (1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M) % M = 1 + (idx1 / 2) % M := by
            have e : 1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M =
                M * V ((idx1 / 2) / M) + (1 + (idx1 / 2) % M) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hmod2 : ((V ((idx2 / 2) / M) + 1) * M) % M = 0 := Nat.mul_mod_left _ M
          rw [heq] at hmod1; omega
        · simp only [c1, c2, ↓reduceIte] at heq
          have hmod1 : ((V ((idx1 / 2) / M) + 1) * M) % M = 0 := Nat.mul_mod_left _ M
          have hmod2 : (1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M) % M = 1 + (idx2 / 2) % M := by
            have e : 1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M =
                M * V ((idx2 / 2) / M) + (1 + (idx2 / 2) % M) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [heq] at hmod1; omega
        · simp only [c1, c2, ↓reduceIte] at heq
          have hV1 : V ((idx1 / 2) / M) + 1 = V ((idx2 / 2) / M) + 1 :=
            Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) heq
          have hueq : (idx1 / 2) / M = (idx2 / 2) / M := hV_inj _ _ hu1 hu2 (by omega)
          have hieq : (idx1 / 2) % M = (idx2 / 2) % M := by omega
          have d1 := Nat.div_add_mod (idx1 / 2) M
          have d2 := Nat.div_add_mod (idx2 / 2) M
          rw [hueq] at d1; omega
      · have e2 : idx2 % 2 ≠ 0 := by omega
        simp only [e1, e2, ↓reduceIte] at heq
        by_cases c1 : (idx1 / 2) % M < M - 1 <;> by_cases c2 : (idx2 / 2) % M < M - 1
        · simp only [c1, c2, ↓reduceIte] at heq
          have hle1 : 1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M < 2 * B * M := by
            have hVu := hV_lt _ hu1
            have : M * (V ((idx1 / 2) / M) + 1) ≤ B * M := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by omega)
            have : M * V ((idx1 / 2) / M) + M = M * (V ((idx1 / 2) / M) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
            omega
          have hle2 : 1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M < 2 * B * M := by
            have hVu := hV_lt _ hu2
            have : M * (V ((idx2 / 2) / M) + 1) ≤ B * M := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by omega)
            have : M * V ((idx2 / 2) / M) + M = M * (V ((idx2 / 2) / M) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
            omega
          have hsum_eq : 1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M =
              1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M := by omega
          have hmod1 : (1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M) % M = 1 + (idx1 / 2) % M := by
            have e : 1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M =
                M * V ((idx1 / 2) / M) + (1 + (idx1 / 2) % M) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hmod2 : (1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M) % M = 1 + (idx2 / 2) % M := by
            have e : 1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M =
                M * V ((idx2 / 2) / M) + (1 + (idx2 / 2) % M) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hieq : (idx1 / 2) % M = (idx2 / 2) % M := by
            have : 1 + (idx1 / 2) % M = 1 + (idx2 / 2) % M := by rw [← hmod1, ← hmod2, hsum_eq]
            omega
          have hVeq : M * V ((idx1 / 2) / M) = M * V ((idx2 / 2) / M) := by omega
          have hVeq' : V ((idx1 / 2) / M) = V ((idx2 / 2) / M) :=
            Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) hVeq
          have hueq : (idx1 / 2) / M = (idx2 / 2) / M := hV_inj _ _ hu1 hu2 hVeq'
          have d1 := Nat.div_add_mod (idx1 / 2) M
          have d2 := Nat.div_add_mod (idx2 / 2) M
          rw [hueq] at d1; omega
        · simp only [c1, c2, ↓reduceIte] at heq
          have hVu := hV_lt _ hu1
          have hle1 : 1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M < 2 * B * M := by
            have : M * (V ((idx1 / 2) / M) + 1) ≤ B * M := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by omega)
            have : M * V ((idx1 / 2) / M) + M = M * (V ((idx1 / 2) / M) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
            omega
          have hadd : (1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M) +
              (2 * B * M - 1 - M * V ((idx1 / 2) / M) - (idx1 / 2) % M) = 2 * B * M := by omega
          rw [heq] at hadd
          have hmod0 : (2 * B * M) % M = 0 := Nat.mul_mod_left (2 * B) M
          have hmodY : (Y ((idx2 / 2) / M) * M) % M = 0 := Nat.mul_mod_left _ M
          have hmodL : (1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M) % M = 1 + (idx1 / 2) % M := by
            have e : 1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M =
                M * V ((idx1 / 2) / M) + (1 + (idx1 / 2) % M) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hmod_sum : (1 + M * V ((idx1 / 2) / M) + (idx1 / 2) % M + Y ((idx2 / 2) / M) * M) % M =
              1 + (idx1 / 2) % M := by
            rw [Nat.add_mod, hmodL, hmodY, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          rw [hadd, hmod0] at hmod_sum; omega
        · simp only [c1, c2, ↓reduceIte] at heq
          have hVu := hV_lt _ hu2
          have hle2 : 1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M < 2 * B * M := by
            have : M * (V ((idx2 / 2) / M) + 1) ≤ B * M := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by omega)
            have : M * V ((idx2 / 2) / M) + M = M * (V ((idx2 / 2) / M) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
            omega
          have hadd : (1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M) +
              (2 * B * M - 1 - M * V ((idx2 / 2) / M) - (idx2 / 2) % M) = 2 * B * M := by omega
          rw [← heq] at hadd
          have hmod0 : (2 * B * M) % M = 0 := Nat.mul_mod_left (2 * B) M
          have hmodY : (Y ((idx1 / 2) / M) * M) % M = 0 := Nat.mul_mod_left _ M
          have hmodL : (1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M) % M = 1 + (idx2 / 2) % M := by
            have e : 1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M =
                M * V ((idx2 / 2) / M) + (1 + (idx2 / 2) % M) := by omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hmod_sum : (1 + M * V ((idx2 / 2) / M) + (idx2 / 2) % M + Y ((idx1 / 2) / M) * M) % M =
              1 + (idx2 / 2) % M := by
            rw [Nat.add_mod, hmodL, hmodY, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          rw [hadd, hmod0] at hmod_sum; omega
        · simp only [c1, c2, ↓reduceIte] at heq
          have hYeq : Y ((idx1 / 2) / M) = Y ((idx2 / 2) / M) :=
            Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) heq
          have hueq : (idx1 / 2) / M = (idx2 / 2) / M := hY_inj _ _ hu1 hu2 hYeq
          have hieq : (idx1 / 2) % M = (idx2 / 2) % M := by omega
          have d1 := Nat.div_add_mod (idx1 / 2) M
          have d2 := Nat.div_add_mod (idx2 / 2) M
          rw [hueq] at d1; omega
    omega
  have h3 : ∀ y, 1 ≤ y → y ≤ 2 * B * M → ∃ idx, idx < 2 * B * M ∧ digitLaneSeq B M V Y idx = y := by
    intro y hy1 hy2
    by_cases hlow : y ≤ B * M
    · let v := (y - 1) / M
      let i := (y - 1) % M
      have hv_lt : v < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr (by omega)
      have hi_lt : i < M := Nat.mod_lt _ (by omega)
      obtain ⟨u, hu, hVu⟩ := hV_surj v hv_lt
      refine ⟨2 * (u * M + i), ?_, ?_⟩
      · have : u * M + i < B * M := by
          have h1 : (u + 1) * M ≤ B * M := Nat.mul_le_mul_right M (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        omega
      · unfold digitLaneSeq; dsimp only
        have hd2 : 2 * (u * M + i) / 2 = u * M + i := Nat.mul_div_right _ (by omega)
        have hm2 : 2 * (u * M + i) % 2 = 0 := Nat.mul_mod_right 2 _
        have hdu : (u * M + i) / M = u := by
          rw [Nat.mul_comm u M, Nat.mul_add_div (by omega : 0 < M), Nat.div_eq_of_lt hi_lt, Nat.add_zero]
        have hmi : (u * M + i) % M = i := by
          rw [Nat.mul_comm u M, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_lt]
        rw [hd2, hm2, hdu, hmi, hVu]
        simp only [↓reduceIte]
        have hdiv : M * v + i = y - 1 := Nat.div_add_mod (y - 1) M
        by_cases hci : i < M - 1
        · simp only [hci, ↓reduceIte]; omega
        · simp only [hci, ↓reduceIte]
          have him : i = M - 1 := by omega
          have : (v + 1) * M = M * v + M := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
    · by_cases hdivM : y % M = 0
      · let q := y / M
        have hqM : q * M = y := by
          have h := Nat.div_add_mod y M
          rw [Nat.mul_comm M (y / M)] at h
          change q * M + y % M = y at h
          omega
        have hq_lo : B + 1 ≤ q := by
          by_cases hok : B + 1 ≤ q
          · exact hok
          · exfalso
            have : q * M ≤ B * M := Nat.mul_le_mul_right M (by omega)
            omega
        have hq_hi : q ≤ 2 * B := by
          by_cases hok : q ≤ 2 * B
          · exact hok
          · exfalso
            have : (2 * B + 1) * M ≤ q * M := Nat.mul_le_mul_right M (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
        obtain ⟨u, hu, hYu⟩ := hY_surj q hq_lo hq_hi
        refine ⟨2 * (u * M + (M - 1)) + 1, ?_, ?_⟩
        · have : u * M + (M - 1) < B * M := by
            have h1 : (u + 1) * M ≤ B * M := Nat.mul_le_mul_right M (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          omega
        · unfold digitLaneSeq; dsimp only
          have hd2 : (2 * (u * M + (M - 1)) + 1) / 2 = u * M + (M - 1) := by omega
          have hm2 : (2 * (u * M + (M - 1)) + 1) % 2 ≠ 0 := by omega
          have hdu : (u * M + (M - 1)) / M = u := by
            rw [Nat.mul_comm u M, Nat.mul_add_div (by omega : 0 < M),
                Nat.div_eq_of_lt (by omega : M - 1 < M), Nat.add_zero]
          have hmi : (u * M + (M - 1)) % M = M - 1 := by
            rw [Nat.mul_comm u M, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
          rw [hd2, hdu, hmi, hYu]
          simp only [hm2, ↓reduceIte, Nat.lt_irrefl]
          exact hqM
      · let x := 2 * B * M - y
        have hx1 : 1 ≤ x := by
          by_cases hok : 1 ≤ x
          · exact hok
          · exfalso
            have hy_eq : y = 2 * B * M := by omega
            rw [hy_eq] at hdivM
            exact hdivM (Nat.mul_mod_left (2 * B) M)
        have hx_lt : x < B * M := by omega
        have hx_mod : x % M ≠ 0 := by
          intro hxm
          have hadd : x + y = 2 * B * M := by omega
          have h0 : (x + y) % M = 0 := by rw [hadd]; exact Nat.mul_mod_left (2 * B) M
          exact hdivM ((mod_add_eq_zero_iff M x y (by omega) hxm).mp h0)
        let v := (x - 1) / M
        let i := (x - 1) % M
        have hv_lt : v < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr (by omega)
        have hi_lt : i < M - 1 := by
          have hltM : i < M := Nat.mod_lt _ (by omega)
          have hdiv : M * v + i = x - 1 := Nat.div_add_mod (x - 1) M
          by_cases hok : i < M - 1
          · exact hok
          · exfalso
            have him : i = M - 1 := by omega
            have hxM : x = (v + 1) * M := by
              have : (v + 1) * M = M * v + M := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
              omega
            exact hx_mod (by rw [hxM]; exact Nat.mul_mod_left (v + 1) M)
        obtain ⟨u, hu, hVu⟩ := hV_surj v hv_lt
        refine ⟨2 * (u * M + i) + 1, ?_, ?_⟩
        · have : u * M + i < B * M := by
            have h1 : (u + 1) * M ≤ B * M := Nat.mul_le_mul_right M (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          omega
        · unfold digitLaneSeq; dsimp only
          have hd2 : (2 * (u * M + i) + 1) / 2 = u * M + i := by omega
          have hm2 : (2 * (u * M + i) + 1) % 2 ≠ 0 := by omega
          have hdu : (u * M + i) / M = u := by
            rw [Nat.mul_comm u M, Nat.mul_add_div (by omega : 0 < M),
                Nat.div_eq_of_lt (by omega : i < M), Nat.add_zero]
          have hmi : (u * M + i) % M = i := by
            rw [Nat.mul_comm u M, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i < M)]
          rw [hd2, hdu, hmi, hVu]
          simp only [hm2, hi_lt, ↓reduceIte]
          have hdiv : M * v + i = x - 1 := Nat.div_add_mod (x - 1) M
          omega
  exact ⟨h1, h2, h3⟩

/-- **Theorem 2b (`digitLane_zero_defect_and_divisors` — Scope `DESIGN`, `FAM-141` / `BND-30`):**
    For EVERY `B ≥ 1`, `M ≥ 2`, valid upper bijections `(V, Y)`, and EVERY divisor `d ∣ M` (`d ≥ 2`):
    `digitLaneSeq B M V Y` has `pairDefect d (2 * B * M) = 0`, exact `AtomQ d` factorization, and
    `8 d · S ≤ (3 d + 1) (2 B M)² + 4 d (2 B M)`.
    In particular, for every `M ≥ 3`, `digit_lanes` sits strictly below `REL-3 = 0.437241`
    purely from its `QColourAtomicDefect` zero-defect certificate, with ceiling approaching `3/8` as `M → ∞`. -/
theorem digitLane_zero_defect_and_divisors (B M : Nat) (hB : 1 ≤ B) (hM : 2 ≤ M)
    (V Y : Nat → Nat) (hVY : ValidUpperVY B V Y) :
    pairDefect M (2 * B * M) (digitLaneSeq B M V Y) = 0 ∧
    (∀ d, 2 ≤ d → d ∣ M →
      pairDefect d (2 * B * M) (digitLaneSeq B M V Y) = 0 ∧
      (∃ atoms : List AtomQ,
        (∀ a ∈ atoms, a.valid d) ∧
        atomsQFlatten atoms = sliceList (digitLaneSeq B M V Y) 0 (2 * B * M)) ∧
      8 * d * distinctSumCount (2 * B * M) (digitLaneSeq B M V Y) ≤
        (3 * d + 1) * (2 * B * M) * (2 * B * M) + 4 * d * (2 * B * M)) := by
  have hp := digitLane_isPerm B M hB hM V Y hVY
  have h2BM : 2 * B * M = 2 * (B * M) := Nat.mul_assoc 2 B M
  have hdef_M : pairDefect M (2 * B * M) (digitLaneSeq B M V Y) = 0 := by
    let atoms := pairBlockAtoms M (digitLaneSeq B M V Y) 0 (B * M)
    have hflat : atomsQFlatten atoms = sliceList (digitLaneSeq B M V Y) 0 (2 * B * M) := by
      have h := pairBlockAtoms_flatten M (digitLaneSeq B M V Y) (B * M) 0
      rwa [← Nat.mul_assoc] at h
    have hval : ∀ a ∈ atoms, a.valid M := by
      apply pairBlockAtoms_valid M (by omega) (digitLaneSeq B M V Y) (B * M) 0
      intro p hp_lt
      simp only [Nat.zero_add]
      unfold digitLaneSeq; dsimp only
      have hd0 : 2 * p / 2 = p := Nat.mul_div_right p (by omega)
      have hm0 : 2 * p % 2 = 0 := Nat.mul_mod_right 2 p
      have hd1 : (2 * p + 1) / 2 = p := by omega
      have hm1 : (2 * p + 1) % 2 ≠ 0 := by omega
      rw [hd0, hm0, hd1]
      simp only [hm1, ↓reduceIte]
      by_cases hi : p % M < M - 1
      · simp only [hi, ↓reduceIte]
        have hu : p / M < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr hp_lt
        have hVu : V (p / M) < B := hVY.1 _ hu
        have hM_le : M * (V (p / M) + 1) ≤ B * M := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by omega)
        have hle : 1 + M * V (p / M) + p % M < 2 * B * M := by
          have : M * V (p / M) + M = M * (V (p / M) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          omega
        have hsum : (1 + M * V (p / M) + p % M) + (2 * B * M - 1 - M * V (p / M) - p % M) =
            2 * B * M := by omega
        rw [hsum]
        exact Nat.mul_mod_left (2 * B) M
      · simp only [hi, ↓reduceIte]
        rw [← Nat.add_mul]
        exact Nat.mul_mod_left _ M
    exact (atomic_decomp_zero_defect M (by omega) (2 * B * M) (digitLaneSeq B M V Y) atoms hval hflat).1
  refine ⟨hdef_M, ?_⟩
  intro d hd hdM
  obtain ⟨k, hk⟩ := hdM
  have hlen_eq : d * (2 * B * k) = 2 * B * M := by
    calc d * (2 * B * k) = 2 * B * (d * k) := by
            rw [← Nat.mul_assoc, Nat.mul_comm d (2 * B), Nat.mul_assoc]
      _ = 2 * B * M := by rw [← hk]
  have hp' : IsPerm (d * (2 * B * k)) (digitLaneSeq B M V Y) := by rw [hlen_eq]; exact hp
  have hdef' : pairDefect M (d * (2 * B * k)) (digitLaneSeq B M V Y) = 0 := by rw [hlen_eq]; exact hdef_M
  have ⟨hdef_d, hdec, hcap⟩ :=
    zero_defect_divisor_cap_and_decomp M d (2 * B * k) (by omega) hd ⟨k, hk⟩ (digitLaneSeq B M V Y) hp' hdef'
  rw [hlen_eq] at hdef_d hdec hcap
  obtain ⟨atoms, hval, hflat, _, _⟩ := hdec
  exact ⟨hdef_d, ⟨atoms, hval, hflat⟩, hcap⟩

/-- **Theorem 2c (`digitLane_full_tower`):** When the upper bijections `(V, Y)` are themselves
    pair-sum-`2B` (`V u + 1 + Y u = 2B` for `u < B - 1` and `(V(B-1)+1, Y(B-1)) = (B, 2B)`),
    `digitLaneSeq B M V Y` achieves `pairDefect d (2BM) = 0` for EVERY divisor `d ∣ B * M` (`2 ≤ d`)
    and `8 · S ≤ 3(2BM)² + 6(2BM)`. -/
theorem digitLane_full_tower (B M : Nat) (hB : 1 ≤ B) (hM : 2 ≤ M) (V Y : Nat → Nat)
    (hVY : ValidUpperVY B V Y)
    (hpair : (∀ u, u < B - 1 → V u + 1 + Y u = 2 * B) ∧ V (B - 1) + 1 = B ∧ Y (B - 1) = 2 * B) :
    pairDefect (B * M) (2 * B * M) (digitLaneSeq B M V Y) = 0 ∧
    (∀ d, 2 ≤ d → d ∣ B * M → pairDefect d (2 * B * M) (digitLaneSeq B M V Y) = 0) ∧
    8 * distinctSumCount (2 * B * M) (digitLaneSeq B M V Y) ≤
      3 * (2 * B * M) * (2 * B * M) + 6 * (2 * B * M) := by
  have hp := digitLane_isPerm B M hB hM V Y hVY
  have heq : 2 * (B * M) = 2 * B * M := (Nat.mul_assoc 2 B M).symm
  have hp' : IsPerm (2 * (B * M)) (digitLaneSeq B M V Y) := by rw [heq]; exact hp
  have hBM2 : 2 ≤ B * M := by
    have : 1 * 2 ≤ B * M := Nat.mul_le_mul hB hM
    omega
  have hres := pair_sum_n_zero_defect (B * M) hBM2 (digitLaneSeq B M V Y) hp' (Or.inl (by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp_lt
      unfold digitLaneSeq; dsimp only
      have hd0 : 2 * p / 2 = p := Nat.mul_div_right p (by omega)
      have hm0 : 2 * p % 2 = 0 := Nat.mul_mod_right 2 p
      have hd1 : (2 * p + 1) / 2 = p := by omega
      have hm1 : (2 * p + 1) % 2 ≠ 0 := by omega
      rw [hd0, hm0, hd1]
      simp only [hm1, ↓reduceIte]
      have hu : p / M < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr (by omega)
      by_cases hi : p % M < M - 1
      · simp only [hi, ↓reduceIte]
        have hVu := hVY.1 _ hu
        have hM_le : M * (V (p / M) + 1) ≤ B * M := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by omega)
        have : M * V (p / M) + M = M * (V (p / M) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [hi, ↓reduceIte]
        have him : p % M = M - 1 := by
          have := Nat.mod_lt p (by omega : 0 < M); omega
        have hu_lt : p / M < B - 1 := by
          by_cases hok : p / M < B - 1
          · exact hok
          · exfalso
            have hueq : p / M = B - 1 := by omega
            have hdiv := Nat.div_add_mod p M
            have h1 : M * (B - 1) + M = M * B := by
              have : (B - 1) + 1 = B := by omega
              calc M * (B - 1) + M = M * ((B - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ = M * B := by rw [this]
            rw [hueq, him] at hdiv
            rw [Nat.mul_comm M B] at h1
            omega
        rw [← Nat.add_mul, hpair.1 _ hu_lt, heq]
    · unfold digitLaneSeq; dsimp only
      have hd0 : (2 * (B * M) - 2) / 2 = B * M - 1 := by omega
      have hm0 : (2 * (B * M) - 2) % 2 = 0 := by omega
      have hdiv_eq : B * M - 1 = M * (B - 1) + (M - 1) := by
        have h1 : M * (B - 1) + M = B * M := by
          have : (B - 1) + 1 = B := by omega
          calc M * (B - 1) + M = M * ((B - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = M * B := by rw [this]
            _ = B * M := Nat.mul_comm M B
        omega
      have hdu : (B * M - 1) / M = B - 1 := by
        rw [hdiv_eq, Nat.mul_add_div (by omega : 0 < M), Nat.div_eq_of_lt (by omega : M - 1 < M), Nat.add_zero]
      have hmi : (B * M - 1) % M = M - 1 := by
        rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
      rw [hd0, hm0, hdu, hmi]
      simp only [↓reduceIte, Nat.lt_irrefl]
      rw [hpair.2.1]
    · unfold digitLaneSeq; dsimp only
      have hd1 : (2 * (B * M) - 1) / 2 = B * M - 1 := by omega
      have hm1 : (2 * (B * M) - 1) % 2 ≠ 0 := by omega
      have hdiv_eq : B * M - 1 = M * (B - 1) + (M - 1) := by
        have h1 : M * (B - 1) + M = B * M := by
          have : (B - 1) + 1 = B := by omega
          calc M * (B - 1) + M = M * ((B - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = M * B := by rw [this]
            _ = B * M := Nat.mul_comm M B
        omega
      have hdu : (B * M - 1) / M = B - 1 := by
        rw [hdiv_eq, Nat.mul_add_div (by omega : 0 < M), Nat.div_eq_of_lt (by omega : M - 1 < M), Nat.add_zero]
      have hmi : (B * M - 1) % M = M - 1 := by
        rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
      rw [hd1, hdu, hmi]
      simp only [hm1, ↓reduceIte, Nat.lt_irrefl]
      rw [hpair.2.2, heq]))
  rw [heq] at hres
  exact hres

/-! ## 3. Base-`b` Digit-Additive Form (`min_digit`, `METH-43`, `BND-25`) -/

/-- Valid single-level pattern `(π, e)` for base `b ≥ 2`:
    `π` bijects `[0, b) → [0, b)` and `e` bijects `[0, b - 1) → [1, b)`. -/
def ValidPattern (b : Nat) (pi e : Nat → Nat) : Prop :=
  2 ≤ b ∧
  (∀ d, d < b → pi d < b) ∧
  (∀ d1 d2, d1 < b → d2 < b → pi d1 = pi d2 → d1 = d2) ∧
  (∀ v, v < b → ∃ d, d < b ∧ pi d = v) ∧
  (∀ d, d < b - 1 → 1 ≤ e d ∧ e d < b) ∧
  (∀ d1 d2, d1 < b - 1 → d2 < b - 1 → e d1 = e d2 → d1 = d2) ∧
  (∀ v, 1 ≤ v → v < b → ∃ d, d < b - 1 ∧ e d = v)

/-- Recursive base-`b` digit-mapped value `∑_{t=1}^k b^{k-t} π(j_t)` (in `[0, b^k)`). -/
def digitVal (b : Nat) : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, _ => 0
  | k + 1, pi, j => b * digitVal b k pi (j / b) + pi (j % b)

/-- Even-position entry `x_j = 1 + digitVal b k pi j` (bijects `[0, b^k) → [1, b^k]`). -/
def xVal (b k : Nat) (pi : Nat → Nat) (j : Nat) : Nat :=
  1 + digitVal b k pi j

/-- Odd-position entry `y_j` (bijects `[0, b^k) → [b^k + 1, 2 b^k]`), defined structurally on `k`. -/
def yVal (b : Nat) : Nat → (Nat → Nat) → (Nat → Nat) → Nat → Nat
  | 0, _, _, _ => 2
  | k + 1, pi, e, j =>
    if j % b = b - 1 then
      b * yVal b k pi e (j / b)
    else
      2 * b ^ (k + 1) - (b - e (j % b)) - b * digitVal b k pi (j / b)

/-- The base-`b` digit-additive sequence of length `2 * b ^ k`, matching `synthesis/min_digit.py`. -/
def minDigitSeq (b k : Nat) (pi e : Nat → Nat) (idx : Nat) : Nat :=
  if idx % 2 = 0 then xVal b k pi (idx / 2) else yVal b k pi e (idx / 2)

theorem pow_pos_of_ge2 (b k : Nat) (hb : 2 ≤ b) : 1 ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have : 1 * 2 ≤ b ^ k * b := Nat.mul_le_mul ih hb
    omega

theorem digitVal_lt (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ k j, j < b ^ k → digitVal b k pi j < b ^ k
  | 0, _, _ => by simp [digitVal]
  | k + 1, j, hj => by
    have hb : 2 ≤ b := hpat.1
    have hq : j / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
      rw [Nat.pow_succ] at hj; exact hj)
    have hr : j % b < b := Nat.mod_lt j (by omega)
    have ih := digitVal_lt b pi e hpat k (j / b) hq
    have hpi : pi (j % b) < b := hpat.2.1 _ hr
    simp only [digitVal, Nat.pow_succ]
    have hmul : b * (digitVal b k pi (j / b) + 1) ≤ b ^ k * b := by
      rw [Nat.mul_comm b]; exact Nat.mul_le_mul_right b ih
    have hexp : b * digitVal b k pi (j / b) + b = b * (digitVal b k pi (j / b) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

theorem digitVal_inj (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ k j1 j2, j1 < b ^ k → j2 < b ^ k → digitVal b k pi j1 = digitVal b k pi j2 → j1 = j2
  | 0, j1, j2, h1, h2, _ => by simp at h1 h2; omega
  | k + 1, j1, j2, h1, h2, heq => by
    have hb : 2 ≤ b := hpat.1
    have hq1 : j1 / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
      rw [Nat.pow_succ] at h1; exact h1)
    have hq2 : j2 / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
      rw [Nat.pow_succ] at h2; exact h2)
    have hr1 : j1 % b < b := Nat.mod_lt j1 (by omega)
    have hr2 : j2 % b < b := Nat.mod_lt j2 (by omega)
    have hpi1 : pi (j1 % b) < b := hpat.2.1 _ hr1
    have hpi2 : pi (j2 % b) < b := hpat.2.1 _ hr2
    simp only [digitVal] at heq
    have hm1 : (b * digitVal b k pi (j1 / b) + pi (j1 % b)) % b = pi (j1 % b) := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hpi1]
    have hm2 : (b * digitVal b k pi (j2 / b) + pi (j2 % b)) % b = pi (j2 % b) := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hpi2]
    have hpieq : pi (j1 % b) = pi (j2 % b) := by rw [← hm1, ← hm2, heq]
    have hreq : j1 % b = j2 % b := hpat.2.2.1 _ _ hr1 hr2 hpieq
    have hdveq : digitVal b k pi (j1 / b) = digitVal b k pi (j2 / b) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (by omega)
    have hqeq : j1 / b = j2 / b := digitVal_inj b pi e hpat k (j1 / b) (j2 / b) hq1 hq2 hdveq
    have d1 := Nat.div_add_mod j1 b
    have d2 := Nat.div_add_mod j2 b
    rw [hqeq] at d1
    omega

theorem digitVal_surj (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ k v, v < b ^ k → ∃ j, j < b ^ k ∧ digitVal b k pi j = v
  | 0, v, hv => ⟨0, by simp, by simp [digitVal]; simp at hv; omega⟩
  | k + 1, v, hv => by
    have hb : 2 ≤ b := hpat.1
    have hvq : v / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
      rw [Nat.pow_succ] at hv; exact hv)
    have hvr : v % b < b := Nat.mod_lt v (by omega)
    obtain ⟨q, hq, hdv⟩ := digitVal_surj b pi e hpat k (v / b) hvq
    obtain ⟨r, hr, hpr⟩ := hpat.2.2.2.1 (v % b) hvr
    refine ⟨b * q + r, ?_, ?_⟩
    · rw [Nat.pow_succ]
      have h1 : b * (q + 1) ≤ b ^ k * b := by
        rw [Nat.mul_comm b]; exact Nat.mul_le_mul_right b hq
      have h2 : b * q + b = b * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    · simp only [digitVal]
      have hd : (b * q + r) / b = q := by
        rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hr, Nat.add_zero]
      have hm : (b * q + r) % b = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      rw [hd, hm, hdv, hpr]
      exact Nat.div_add_mod v b

theorem yVal_bounds (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ k j, j < b ^ k → b ^ k + 1 ≤ yVal b k pi e j ∧ yVal b k pi e j ≤ 2 * b ^ k
  | 0, _, _ => by simp [yVal]
  | k + 1, j, hj => by
    have hb : 2 ≤ b := hpat.1
    have hq : j / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
      rw [Nat.pow_succ] at hj; exact hj)
    have hr : j % b < b := Nat.mod_lt j (by omega)
    simp only [yVal]
    by_cases hlast : j % b = b - 1
    · simp only [hlast, ↓reduceIte]
      have ih := yVal_bounds b pi e hpat k (j / b) hq
      rw [Nat.pow_succ]
      have hlo : b * (b ^ k + 1) ≤ b * yVal b k pi e (j / b) := Nat.mul_le_mul_left b ih.1
      have hhi : b * yVal b k pi e (j / b) ≤ b * (2 * b ^ k) := Nat.mul_le_mul_left b ih.2
      have ea : b * (b ^ k + 1) = b ^ k * b + b := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b]
      have eb : b * (2 * b ^ k) = 2 * (b ^ k * b) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc, Nat.mul_comm b (b ^ k)]
      omega
    · simp only [hlast, ↓reduceIte]
      have hdv := digitVal_lt b pi e hpat k (j / b) hq
      have he := hpat.2.2.2.2.1 (j % b) (by omega)
      have hpow : b ^ (k + 1) = b * b ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hle : b * (digitVal b k pi (j / b) + 1) ≤ b * b ^ k := Nat.mul_le_mul_left b hdv
      have hexp : b * digitVal b k pi (j / b) + b = b * (digitVal b k pi (j / b) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      omega

theorem yVal_inj (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ k j1 j2, j1 < b ^ k → j2 < b ^ k → yVal b k pi e j1 = yVal b k pi e j2 → j1 = j2
  | 0, j1, j2, h1, h2, _ => by simp at h1 h2; omega
  | k + 1, j1, j2, h1, h2, heq => by
    have hb : 2 ≤ b := hpat.1
    have hq1 : j1 / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
      rw [Nat.pow_succ] at h1; exact h1)
    have hq2 : j2 / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
      rw [Nat.pow_succ] at h2; exact h2)
    have hr1 : j1 % b < b := Nat.mod_lt j1 (by omega)
    have hr2 : j2 % b < b := Nat.mod_lt j2 (by omega)
    have hpow : b ^ (k + 1) = b * b ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hform : ∀ j, j < b ^ (k + 1) → j % b ≠ b - 1 →
        yVal b (k + 1) pi e j = b * (2 * b ^ k - 1 - digitVal b k pi (j / b)) + e (j % b) := by
      intro j hj hne
      have hqj : j / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
        rw [Nat.pow_succ] at hj; exact hj)
      have hdv := digitVal_lt b pi e hpat k (j / b) hqj
      have hej := hpat.2.2.2.2.1 (j % b) (by have := Nat.mod_lt j (by omega : 0 < b); omega)
      simp only [yVal, hne, ↓reduceIte]
      have hsub : b * (2 * b ^ k - 1 - digitVal b k pi (j / b)) + b + b * digitVal b k pi (j / b) =
          2 * b ^ (k + 1) := by
        have h1 : (2 * b ^ k - 1 - digitVal b k pi (j / b)) + 1 + digitVal b k pi (j / b) = 2 * b ^ k := by
          omega
        calc b * (2 * b ^ k - 1 - digitVal b k pi (j / b)) + b + b * digitVal b k pi (j / b)
            = b * ((2 * b ^ k - 1 - digitVal b k pi (j / b)) + 1 + digitVal b k pi (j / b)) := by
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          _ = b * (2 * b ^ k) := by rw [h1]
          _ = 2 * b ^ (k + 1) := by
                rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
      omega
    by_cases c1 : j1 % b = b - 1 <;> by_cases c2 : j2 % b = b - 1
    · simp only [yVal, c1, c2, ↓reduceIte] at heq
      have hy := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) heq
      have hqeq := yVal_inj b pi e hpat k (j1 / b) (j2 / b) hq1 hq2 hy
      have d1 := Nat.div_add_mod j1 b
      have d2 := Nat.div_add_mod j2 b
      rw [hqeq] at d1; omega
    · have hf2 := hform j2 h2 c2
      have he2 := hpat.2.2.2.2.1 (j2 % b) (by omega)
      rw [hf2] at heq
      have hlhs : yVal b (k + 1) pi e j1 = b * yVal b k pi e (j1 / b) := by
        simp only [yVal, c1, ↓reduceIte]
      rw [hlhs] at heq
      have hm1 : (b * yVal b k pi e (j1 / b)) % b = 0 := Nat.mul_mod_right b _
      have hm2 : (b * (2 * b ^ k - 1 - digitVal b k pi (j2 / b)) + e (j2 % b)) % b = e (j2 % b) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he2.2]
      rw [heq] at hm1; omega
    · have hf1 := hform j1 h1 c1
      have he1 := hpat.2.2.2.2.1 (j1 % b) (by omega)
      rw [hf1] at heq
      have hrhs : yVal b (k + 1) pi e j2 = b * yVal b k pi e (j2 / b) := by
        simp only [yVal, c2, ↓reduceIte]
      rw [hrhs] at heq
      have hm1 : (b * (2 * b ^ k - 1 - digitVal b k pi (j1 / b)) + e (j1 % b)) % b = e (j1 % b) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he1.2]
      have hm2 : (b * yVal b k pi e (j2 / b)) % b = 0 := Nat.mul_mod_right b _
      rw [heq] at hm1; omega
    · have hf1 := hform j1 h1 c1
      have hf2 := hform j2 h2 c2
      rw [hf1, hf2] at heq
      have he1 := hpat.2.2.2.2.1 (j1 % b) (by omega)
      have he2 := hpat.2.2.2.2.1 (j2 % b) (by omega)
      have hm1 : (b * (2 * b ^ k - 1 - digitVal b k pi (j1 / b)) + e (j1 % b)) % b = e (j1 % b) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he1.2]
      have hm2 : (b * (2 * b ^ k - 1 - digitVal b k pi (j2 / b)) + e (j2 % b)) % b = e (j2 % b) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he2.2]
      have heeq : e (j1 % b) = e (j2 % b) := by rw [← hm1, ← hm2, heq]
      have hreq : j1 % b = j2 % b := hpat.2.2.2.2.2.1 _ _ (by omega) (by omega) heeq
      have hmul : b * (2 * b ^ k - 1 - digitVal b k pi (j1 / b)) =
          b * (2 * b ^ k - 1 - digitVal b k pi (j2 / b)) := by omega
      have hsub := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) hmul
      have hdv1 := digitVal_lt b pi e hpat k (j1 / b) hq1
      have hdv2 := digitVal_lt b pi e hpat k (j2 / b) hq2
      have hqeq := digitVal_inj b pi e hpat k (j1 / b) (j2 / b) hq1 hq2 (by omega)
      have d1 := Nat.div_add_mod j1 b
      have d2 := Nat.div_add_mod j2 b
      rw [hqeq] at d1; omega

theorem yVal_surj (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ k y, b ^ k + 1 ≤ y → y ≤ 2 * b ^ k → ∃ j, j < b ^ k ∧ yVal b k pi e j = y
  | 0, y, h1, h2 => ⟨0, by simp, by simp [yVal]; simp at h1 h2; omega⟩
  | k + 1, y, h1, h2 => by
    have hb : 2 ≤ b := hpat.1
    have hpow : b ^ (k + 1) = b * b ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hdiv : y % b = 0
    · let yq := y / b
      have hyq : b * yq = y := by
        have h := Nat.div_add_mod y b
        change b * yq + y % b = y at h
        omega
      have hlo : b ^ k + 1 ≤ yq := by
        by_cases hok : b ^ k + 1 ≤ yq
        · exact hok
        · exfalso
          have : b * yq ≤ b * b ^ k := Nat.mul_le_mul_left b (by omega)
          omega
      have hhi : yq ≤ 2 * b ^ k := by
        by_cases hok : yq ≤ 2 * b ^ k
        · exact hok
        · exfalso
          have : b * (2 * b ^ k + 1) ≤ b * yq := Nat.mul_le_mul_left b (by omega)
          have : b * (2 * b ^ k + 1) = 2 * b ^ (k + 1) + b := by
            rw [Nat.mul_add, Nat.mul_one, hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
          omega
      obtain ⟨q, hq, hy⟩ := yVal_surj b pi e hpat k yq hlo hhi
      refine ⟨b * q + (b - 1), ?_, ?_⟩
      · have hmul : b * (q + 1) ≤ b * b ^ k := Nat.mul_le_mul_left b hq
        have hexp : b * q + b = b * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [yVal]
        have hd : (b * q + (b - 1)) / b = q := by
          rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt (by omega : b - 1 < b), Nat.add_zero]
        have hm : (b * q + (b - 1)) % b = b - 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b - 1 < b)]
        rw [hm, hd]
        simp only [↓reduceIte, hy, hyq]
    · let yq := y / b
      let yr := y % b
      have hyr1 : 1 ≤ yr := by omega
      have hyr2 : yr < b := Nat.mod_lt y (by omega)
      have hy_eq : b * yq + yr = y := Nat.div_add_mod y b
      have hyq_lo : b ^ k ≤ yq := by
        by_cases hok : b ^ k ≤ yq
        · exact hok
        · exfalso
          have : b * (yq + 1) ≤ b * b ^ k := Nat.mul_le_mul_left b (by omega)
          have : b * yq + b = b * (yq + 1) := by rw [Nat.mul_add, Nat.mul_one]
          omega
      have hyq_hi : yq < 2 * b ^ k := by
        by_cases hok : yq < 2 * b ^ k
        · exact hok
        · exfalso
          have : b * (2 * b ^ k) ≤ b * yq := Nat.mul_le_mul_left b (by omega)
          have : b * (2 * b ^ k) = 2 * b ^ (k + 1) := by
            rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
          omega
      let v := 2 * b ^ k - 1 - yq
      have hv_lt : v < b ^ k := by omega
      obtain ⟨q, hq, hdv⟩ := digitVal_surj b pi e hpat k v hv_lt
      obtain ⟨r, hr, her⟩ := hpat.2.2.2.2.2.2 yr hyr1 hyr2
      refine ⟨b * q + r, ?_, ?_⟩
      · have hmul : b * (q + 1) ≤ b * b ^ k := Nat.mul_le_mul_left b hq
        have hexp : b * q + b = b * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · simp only [yVal]
        have hd : (b * q + r) / b = q := by
          rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt (by omega : r < b), Nat.add_zero]
        have hm : (b * q + r) % b = r := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < b)]
        have hr_ne : r ≠ b - 1 := by omega
        rw [hm, hd]
        simp only [hr_ne, ↓reduceIte, her, hdv]
        have htot : b * yq + b + b * v = 2 * b ^ (k + 1) := by
          have hsum : yq + 1 + v = 2 * b ^ k := by omega
          calc b * yq + b + b * v = b * (yq + 1 + v) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
            _ = b * (2 * b ^ k) := by rw [hsum]
            _ = 2 * b ^ (k + 1) := by rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
        omega

/-- **Theorem 3a (`minDigit_isPerm` — First Core Lean 4 verification of `METH-43` permutation):**
    For EVERY `b ≥ 2`, `k ≥ 0`, and valid `(π, e)`, `minDigitSeq b k pi e` is a permutation of
    `{1, …, 2 * b ^ k}`. -/
theorem minDigit_isPerm (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    IsPerm (2 * b ^ k) (minDigitSeq b k pi e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro idx hidx
    unfold minDigitSeq
    by_cases hev : idx % 2 = 0
    · simp only [hev, ↓reduceIte, xVal]
      have hdv := digitVal_lt b pi e hpat k (idx / 2) (by omega)
      omega
    · simp only [hev, ↓reduceIte]
      have hy := yVal_bounds b pi e hpat k (idx / 2) (by omega)
      omega
  · intro idx1 idx2 h1 h2 heq
    unfold minDigitSeq at heq
    by_cases e1 : idx1 % 2 = 0 <;> by_cases e2 : idx2 % 2 = 0
    · simp only [e1, e2, ↓reduceIte, xVal] at heq
      have hq := digitVal_inj b pi e hpat k (idx1 / 2) (idx2 / 2) (by omega) (by omega) (by omega)
      omega
    · simp only [e1, e2, ↓reduceIte, xVal] at heq
      have hdv := digitVal_lt b pi e hpat k (idx1 / 2) (by omega)
      have hy := yVal_bounds b pi e hpat k (idx2 / 2) (by omega)
      omega
    · simp only [e1, e2, ↓reduceIte, xVal] at heq
      have hy := yVal_bounds b pi e hpat k (idx1 / 2) (by omega)
      have hdv := digitVal_lt b pi e hpat k (idx2 / 2) (by omega)
      omega
    · simp only [e1, e2, ↓reduceIte] at heq
      have hq := yVal_inj b pi e hpat k (idx1 / 2) (idx2 / 2) (by omega) (by omega) heq
      omega
  · intro y hy1 hy2
    by_cases hlow : y ≤ b ^ k
    · obtain ⟨j, hj, hdv⟩ := digitVal_surj b pi e hpat k (y - 1) (by omega)
      refine ⟨2 * j, by omega, ?_⟩
      unfold minDigitSeq
      have hm : 2 * j % 2 = 0 := Nat.mul_mod_right 2 j
      have hd : 2 * j / 2 = j := Nat.mul_div_right j (by omega)
      simp only [hm, hd, ↓reduceIte, xVal, hdv]
      omega
    · obtain ⟨j, hj, hyj⟩ := yVal_surj b pi e hpat k y (by omega) hy2
      refine ⟨2 * j + 1, by omega, ?_⟩
      unfold minDigitSeq
      have hm : (2 * j + 1) % 2 ≠ 0 := by omega
      have hd : (2 * j + 1) / 2 = j := by omega
      simp only [hm, hd, ↓reduceIte, hyj]

/-! ### 3.1 Exact Closed-Form Digit-Additivity (`F_k(j)` and `G_k(j)`) -/

/-- Sum of `π(u) + e(u)` for `u < d`. -/
def prefPE (pi e : Nat → Nat) (d : Nat) : Nat :=
  sumTo (fun u => pi u + e u) d

/-- Single-digit weight for `F_k`: `W_F(d) = d * (2 b^k - b + 1) + ∑_{u<d}(π(u) + e(u))`. -/
def wF (b k : Nat) (pi e : Nat → Nat) (d : Nat) : Nat :=
  d * (2 * b ^ k - b + 1) + prefPE pi e d

/-- Single-digit weight for `G_k`: `W_G(d) = W_F(d) + π(d)`. -/
def wG (b k : Nat) (pi e : Nat → Nat) (d : Nat) : Nat :=
  wF b k pi e d + pi d

/-- Base-`b` digit-additive evaluation `∑_{i<k} b^i W(j_i)` (defined structurally on `k`). -/
def digitSum (b : Nat) (W : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, j => b * digitSum b W k (j / b) + W (j % b)

/-- Helper: `sumTo f m = ((List.range m).map f).sum`. -/
theorem sumTo_eq_map_sum (f : Nat → Nat) : ∀ m, sumTo f m = ((List.range m).map f).sum
  | 0 => by simp [sumTo]
  | m + 1 => by
    simp only [sumTo, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
    rw [sumTo_eq_map_sum f m]

/-- Helper: sum of a permutation of `0 .. m - 1` is `m * (m - 1) / 2` (stated cleanly as `2 * sum = m * (m - 1)`). -/
theorem two_mul_sumTo_id : ∀ m, 2 * sumTo (fun u => u) m = m * (m - 1)
  | 0 => by simp [sumTo]
  | m + 1 => by
    have ih := two_mul_sumTo_id m
    simp only [sumTo, Nat.add_sub_cancel]
    have e1 : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
    omega

theorem perm_sum_eq {l1 l2 : List Nat} (hp : l1.Perm l2) : l1.sum = l2.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumTo_bijection_zero (m : Nat) (f : Nat → Nat)
    (h1 : ∀ u, u < m → f u < m)
    (h2 : ∀ u1 u2, u1 < m → u2 < m → f u1 = f u2 → u1 = u2)
    (h3 : ∀ v, v < m → ∃ u, u < m ∧ f u = v) :
    sumTo f m = sumTo (fun u => u) m := by
  rw [sumTo_eq_map_sum, sumTo_eq_map_sum]
  have hperm : ((List.range m).map f).Perm (List.range m) := by
    have hnd1 : ((List.range m).map f).Nodup :=
      nodup_map_on f (List.range m) List.nodup_range (fun a ha b hb e =>
        h2 a b (List.mem_range.mp ha) (List.mem_range.mp hb) e)
    have hnd2 : (List.range m).Nodup := List.nodup_range
    rw [List.perm_iff_count]
    intro x
    have hiff : x ∈ (List.range m).map f ↔ x ∈ List.range m := by
      simp only [List.mem_map, List.mem_range]
      exact ⟨fun ⟨u, hu, he⟩ => he ▸ h1 u hu, fun hx => h3 x hx⟩
    by_cases hm : x ∈ (List.range m).map f
    · rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
      simp [hm, hiff.mp hm]
    · rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
      simp [hm, mt hiff.mpr hm]
  have hsum := perm_sum_eq hperm
  simpa using hsum

/-- Exact sum identity for any valid `(π, e)`: `∑_{d<b} π(d) + ∑_{d<b-1} e(d) = b * (b - 1)`. -/
theorem validPattern_sum_pi_e (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    sumTo pi b + sumTo e (b - 1) = b * (b - 1) := by
  have hb : 2 ≤ b := hpat.1
  have hpi : sumTo pi b = sumTo (fun u => u) b :=
    sumTo_bijection_zero b pi hpat.2.1 hpat.2.2.1 hpat.2.2.2.1
  have he_shift : sumTo (fun u => e u - 1) (b - 1) = sumTo (fun u => u) (b - 1) := by
    apply sumTo_bijection_zero (b - 1) (fun u => e u - 1)
    · intro u hu; have := hpat.2.2.2.2.1 u hu; omega
    · intro u1 u2 h1 h2 heq
      have a1 := hpat.2.2.2.2.1 u1 h1
      have a2 := hpat.2.2.2.2.1 u2 h2
      exact hpat.2.2.2.2.2.1 u1 u2 h1 h2 (by omega)
    · intro v hv
      obtain ⟨u, hu, heu⟩ := hpat.2.2.2.2.2.2 (v + 1) (by omega) (by omega)
      exact ⟨u, hu, by omega⟩
  have he_add : sumTo e (b - 1) = sumTo (fun u => e u - 1) (b - 1) + (b - 1) := by
    have h1 : sumTo e (b - 1) = sumTo (fun u => (e u - 1) + 1) (b - 1) := by
      apply sumTo_ext; intro u hu; have := hpat.2.2.2.2.1 u hu; omega
    rw [h1, sumTo_add, sumTo_const, Nat.mul_one]
  have h2b := two_mul_sumTo_id b
  have h2b1 := two_mul_sumTo_id (b - 1)
  have hrel : (b - 1) * (b - 1 - 1) + 2 * (b - 1) = b * (b - 1) := by
    have : (b - 1 - 1) + 2 = b := by omega
    calc (b - 1) * (b - 1 - 1) + 2 * (b - 1)
        = (b - 1) * (b - 1 - 1) + (b - 1) * 2 := by rw [Nat.mul_comm 2 (b - 1)]
      _ = (b - 1) * ((b - 1 - 1) + 2) := (Nat.mul_add _ _ _).symm
      _ = (b - 1) * b := by rw [this]
      _ = b * (b - 1) := Nat.mul_comm _ _
  omega

/-- Linear shift property of `digitSum`: adding `c * d` to `W(d)` shifts `digitSum` by `c * j`. -/
theorem digitSum_add_linear (b : Nat) (hb : 2 ≤ b) (W : Nat → Nat) (c : Nat) :
    ∀ k j, j < b ^ k → digitSum b (fun d => W d + c * d) k j = digitSum b W k j + c * j
  | 0, j, hj => by simp at hj; subst hj; simp [digitSum]
  | k + 1, j, hj => by
    have hq : j / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
      rw [Nat.pow_succ] at hj; exact hj)
    have ih := digitSum_add_linear b hb W c k (j / b) hq
    simp only [digitSum, ih, Nat.mul_add]
    have hj_eq : b * (j / b) + j % b = j := Nat.div_add_mod j b
    have e1 : b * (c * (j / b)) + c * (j % b) = c * j := by
      calc b * (c * (j / b)) + c * (j % b)
          = c * (b * (j / b)) + c * (j % b) := by rw [Nat.mul_left_comm b c (j / b)]
        _ = c * (b * (j / b) + j % b) := (Nat.mul_add _ _ _).symm
        _ = c * j := by rw [hj_eq]
    omega

/-- Pair sum inside a `b`-block at level `k + 1` for `r < b - 1` (independent of `q`!). -/
theorem minDigit_pair_interior (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e)
    (q r : Nat) (hq : q < b ^ k) (hr : r < b - 1) :
    xVal b (k + 1) pi (b * q + r) + yVal b (k + 1) pi e (b * q + r) =
      (2 * b ^ (k + 1) - b + 1) + (pi r + e r) := by
  have hb : 2 ≤ b := hpat.1
  have hd : (b * q + r) / b = q := by
    rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt (by omega : r < b), Nat.add_zero]
  have hm : (b * q + r) % b = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < b)]
  have hrne : r ≠ b - 1 := by omega
  have hdv := digitVal_lt b pi e hpat k q hq
  have he := hpat.2.2.2.2.1 r hr
  have hpow : b ^ (k + 1) = b * b ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hle : b * (digitVal b k pi q + 1) ≤ b * b ^ k := Nat.mul_le_mul_left b hdv
  have hexp : b * digitVal b k pi q + b = b * (digitVal b k pi q + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  simp only [xVal, digitVal, yVal, hd, hm, hrne, ↓reduceIte]
  omega

/-- Partial sum across the first `r` pairs (`r < b`) inside `b`-block `q` at level `k + 1`. -/
theorem minDigit_block_partial (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e)
    (q : Nat) (hq : q < b ^ k) :
    ∀ r, r ≤ b - 1 →
      rangeSum (minDigitSeq b (k + 1) pi e) (2 * (b * q)) (2 * r) = wF b (k + 1) pi e r
  | 0, _ => by simp [rangeSum, wF, prefPE, sumTo]
  | r + 1, hr => by
    have ih := minDigit_block_partial b k pi e hpat q hq r (by omega)
    have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [h2, rangeSum_add, ih]
    have hstep : rangeSum (minDigitSeq b (k + 1) pi e) (2 * (b * q) + 2 * r) 2 =
        xVal b (k + 1) pi (b * q + r) + yVal b (k + 1) pi e (b * q + r) := by
      simp only [rangeSum, Nat.zero_add, Nat.add_zero, minDigitSeq]
      have e0 : 2 * (b * q) + 2 * r = 2 * (b * q + r) := by omega
      rw [e0]
      have hm0 : 2 * (b * q + r) % 2 = 0 := Nat.mul_mod_right 2 _
      have hd0 : 2 * (b * q + r) / 2 = b * q + r := Nat.mul_div_right _ (by omega)
      have hm1 : (2 * (b * q + r) + 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * (b * q + r) + 1) / 2 = b * q + r := by omega
      simp only [hm0, hd0, hm1, hd1, ↓reduceIte]
    rw [hstep, minDigit_pair_interior b k pi e hpat q r hq (by omega)]
    unfold wF prefPE
    simp only [sumTo, Nat.add_mul, Nat.one_mul]
    omega

/-- Full sum of one `b`-block `q` at level `k + 1`:
    `b * (x_q^{(k)} + y_q^{(k)}) + 2 * (b - 1) * b^(k+1)`! -/
theorem minDigit_block_full (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e)
    (q : Nat) (hq : q < b ^ k) :
    rangeSum (minDigitSeq b (k + 1) pi e) (2 * (b * q)) (2 * b) =
      b * (xVal b k pi q + yVal b k pi e q) + 2 * (b - 1) * b ^ (k + 1) := by
  have hb : 2 ≤ b := hpat.1
  have h2b : 2 * b = 2 * (b - 1) + 2 := by omega
  rw [h2b, rangeSum_add, minDigit_block_partial b k pi e hpat q hq (b - 1) (Nat.le_refl _)]
  have hlast : rangeSum (minDigitSeq b (k + 1) pi e) (2 * (b * q) + 2 * (b - 1)) 2 =
      xVal b (k + 1) pi (b * q + (b - 1)) + yVal b (k + 1) pi e (b * q + (b - 1)) := by
    simp only [rangeSum, Nat.zero_add, Nat.add_zero, minDigitSeq]
    have e0 : 2 * (b * q) + 2 * (b - 1) = 2 * (b * q + (b - 1)) := by omega
    rw [e0]
    have hm0 : 2 * (b * q + (b - 1)) % 2 = 0 := Nat.mul_mod_right 2 _
    have hd0 : 2 * (b * q + (b - 1)) / 2 = b * q + (b - 1) := Nat.mul_div_right _ (by omega)
    have hm1 : (2 * (b * q + (b - 1)) + 1) % 2 ≠ 0 := by omega
    have hd1 : (2 * (b * q + (b - 1)) + 1) / 2 = b * q + (b - 1) := by omega
    simp only [hm0, hd0, hm1, hd1, ↓reduceIte]
  rw [hlast]
  have hd : (b * q + (b - 1)) / b = q := by
    rw [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt (by omega : b - 1 < b), Nat.add_zero]
  have hm : (b * q + (b - 1)) % b = b - 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b - 1 < b)]
  simp only [xVal, digitVal, yVal, hd, hm, ↓reduceIte, wF, prefPE]
  have hpe : sumTo (fun u => pi u + e u) (b - 1) + pi (b - 1) = b * (b - 1) := by
    rw [sumTo_add]
    have hpi_b : sumTo pi (b - 1) + pi (b - 1) = sumTo pi b := by
      have hb1 : sumTo pi b = sumTo pi ((b - 1) + 1) := congrArg (sumTo pi) (by omega)
      rw [hb1, sumTo]
    have htot := validPattern_sum_pi_e b pi e hpat
    omega
  have hpow_ge : b ≤ 2 * b ^ (k + 1) := by
    have h1 := pow_pos_of_ge2 b k hb
    rw [Nat.pow_succ]
    have : 1 * b ≤ b ^ k * b := Nat.mul_le_mul_right b h1
    omega
  have hsub_mul : (b - 1) * (2 * b ^ (k + 1) - b + 1) + b * (b - 1) =
      2 * (b - 1) * b ^ (k + 1) + (b - 1) := by
    have h1 : (2 * b ^ (k + 1) - b + 1) + b = 2 * b ^ (k + 1) + 1 := by omega
    calc (b - 1) * (2 * b ^ (k + 1) - b + 1) + b * (b - 1)
        = (b - 1) * (2 * b ^ (k + 1) - b + 1) + (b - 1) * b := by rw [Nat.mul_comm b (b - 1)]
      _ = (b - 1) * ((2 * b ^ (k + 1) - b + 1) + b) := (Nat.mul_add _ _ _).symm
      _ = (b - 1) * (2 * b ^ (k + 1) + 1) := by rw [h1]
      _ = (b - 1) * (2 * b ^ (k + 1)) + (b - 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 * (b - 1) * b ^ (k + 1) + (b - 1) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (b - 1) 2, Nat.mul_assoc]
  have hbx : b * (1 + digitVal b k pi q + yVal b k pi e q) =
      b + b * digitVal b k pi q + b * yVal b k pi e q := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-- Exact level-to-level prefix recursion: `F_{k+1}(b * q) = b * F_k(q) + q * 2 * (b - 1) * b^(k+1)`. -/
theorem minDigit_prefix_F_mul (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ q, q ≤ b ^ k →
      rangeSum (minDigitSeq b (k + 1) pi e) 0 (2 * (b * q)) =
        b * rangeSum (minDigitSeq b k pi e) 0 (2 * q) + q * (2 * (b - 1) * b ^ (k + 1))
  | 0, _ => by simp [rangeSum]
  | q + 1, hq => by
    have ih := minDigit_prefix_F_mul b k pi e hpat q (by omega)
    have hsplit1 : 2 * (b * (q + 1)) = 2 * (b * q) + 2 * b := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
    have hsplit0 : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [hsplit1, rangeSum_add, Nat.zero_add, ih, minDigit_block_full b k pi e hpat q (by omega)]
    rw [hsplit0, rangeSum_add, Nat.zero_add]
    have hstep0 : rangeSum (minDigitSeq b k pi e) (2 * q) 2 =
        xVal b k pi q + yVal b k pi e q := by
      simp only [rangeSum, Nat.zero_add, Nat.add_zero, minDigitSeq]
      have hm0 : 2 * q % 2 = 0 := Nat.mul_mod_right 2 q
      have hd0 : 2 * q / 2 = q := Nat.mul_div_right q (by omega)
      have hm1 : (2 * q + 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * q + 1) / 2 = q := by omega
      simp only [hm0, hd0, hm1, hd1, ↓reduceIte]
    rw [hstep0, Nat.add_mul, Nat.one_mul]
    have hmul_b : b * (rangeSum (minDigitSeq b k pi e) 0 (2 * q) + (xVal b k pi q + yVal b k pi e q)) =
        b * rangeSum (minDigitSeq b k pi e) 0 (2 * q) + b * (xVal b k pi q + yVal b k pi e q) :=
      Nat.mul_add _ _ _
    rw [hmul_b]
    omega

/-- **Theorem 3b (`minDigit_prefix_F` — Exact Closed-Form Digit-Additivity for `F_k`):**
    For EVERY `b ≥ 2, k ≥ 0`, valid `(π, e)`, and `j < b^k`:
      `rangeSum (minDigitSeq b k pi e) 0 (2 * j) = digitSum b (wF b k pi e) k j`. -/
theorem minDigit_prefix_F (b : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    ∀ k j, j < b ^ k →
      rangeSum (minDigitSeq b k pi e) 0 (2 * j) = digitSum b (wF b k pi e) k j
  | 0, j, hj => by simp at hj; subst hj; simp [rangeSum, digitSum]
  | k + 1, j, hj => by
    have hb : 2 ≤ b := hpat.1
    have hq : j / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
      rw [Nat.pow_succ] at hj; exact hj)
    have hr : j % b < b := Nat.mod_lt j (by omega)
    have hj_eq : b * (j / b) + j % b = j := Nat.div_add_mod j b
    have h2j : 2 * j = 2 * (b * (j / b)) + 2 * (j % b) := by omega
    rw [h2j, rangeSum_add, Nat.zero_add,
        minDigit_prefix_F_mul b k pi e hpat (j / b) (by omega),
        minDigit_block_partial b k pi e hpat (j / b) hq (j % b) (by omega),
        minDigit_prefix_F b pi e hpat k (j / b) hq]
    cases k with
    | zero =>
      have hq0 : j / b = 0 := Nat.div_eq_of_lt (by simpa [Nat.pow_one] using hj)
      simp [digitSum, hq0]
    | succ m =>
      have hw_rel : ∀ d, wF b (m + 2) pi e d = wF b (m + 1) pi e d + (2 * (b - 1) * b ^ (m + 1)) * d := by
        intro d
        unfold wF
        have hbk_ge : b ≤ b ^ (m + 1) := by
          rw [Nat.pow_succ]
          have := pow_pos_of_ge2 b m hb
          have : 1 * b ≤ b ^ m * b := Nat.mul_le_mul_right b this
          omega
        have hdiff : 2 * b ^ (m + 2) - b + 1 = (2 * b ^ (m + 1) - b + 1) + 2 * (b - 1) * b ^ (m + 1) := by
          have e1 : 2 * (b - 1) * b ^ (m + 1) + 2 * b ^ (m + 1) = 2 * b ^ (m + 2) := by
            have hb1 : (b - 1) + 1 = b := by omega
            calc 2 * (b - 1) * b ^ (m + 1) + 2 * b ^ (m + 1)
                = 2 * ((b - 1) * b ^ (m + 1) + 1 * b ^ (m + 1)) := by
                    rw [Nat.mul_add, Nat.one_mul, Nat.mul_assoc]
              _ = 2 * (((b - 1) + 1) * b ^ (m + 1)) := by rw [← Nat.add_mul]
              _ = 2 * (b * b ^ (m + 1)) := by rw [hb1]
              _ = 2 * (b ^ (m + 1) * b) := by rw [Nat.mul_comm b]
              _ = 2 * b ^ (m + 2) := by rw [← Nat.pow_succ]
          omega
        rw [hdiff, Nat.mul_add, Nat.mul_comm d (2 * (b - 1) * b ^ (m + 1))]
        omega
      have hds_ext : digitSum b (wF b (m + 2) pi e) (m + 1) (j / b) =
          digitSum b (fun d => wF b (m + 1) pi e d + (2 * (b - 1) * b ^ (m + 1)) * d) (m + 1) (j / b) := by
        have hfun : wF b (m + 2) pi e = fun d => wF b (m + 1) pi e d + (2 * (b - 1) * b ^ (m + 1)) * d := by
          funext d; exact hw_rel d
        rw [hfun]
      have hds_step : digitSum b (wF b (m + 2) pi e) (m + 2) j =
          b * digitSum b (wF b (m + 2) pi e) (m + 1) (j / b) + wF b (m + 2) pi e (j % b) := rfl
      rw [hds_step, hds_ext,
          digitSum_add_linear b hb (wF b (m + 1) pi e) (2 * (b - 1) * b ^ (m + 1)) (m + 1) (j / b) hq,
          Nat.mul_add]
      have emul : b * (2 * (b - 1) * b ^ (m + 1) * (j / b)) =
          (j / b) * (2 * (b - 1) * b ^ (m + 2)) := by
        calc b * (2 * (b - 1) * b ^ (m + 1) * (j / b))
            = (j / b) * (b * (2 * (b - 1) * b ^ (m + 1))) := by
                rw [Nat.mul_comm (2 * (b - 1) * b ^ (m + 1)) (j / b), Nat.mul_left_comm]
          _ = (j / b) * (2 * (b - 1) * (b ^ (m + 1) * b)) := by
                congr 1; rw [Nat.mul_left_comm b (2 * (b - 1)), Nat.mul_comm b (b ^ (m + 1))]
          _ = (j / b) * (2 * (b - 1) * b ^ (m + 2)) := by rw [← Nat.pow_succ]
      rw [emul]

/-- **Theorem 3c (`minDigit_prefix_G` — Exact Closed-Form Digit-Additivity for `G_k`):**
    For EVERY `b ≥ 2, k ≥ 0`, valid `(π, e)`, and `j < b^k`:
      `rangeSum (minDigitSeq b k pi e) 0 (2 * j + 1) = 1 + digitSum b (wG b k pi e) k j`. -/
theorem minDigit_prefix_G (b k : Nat) (pi e : Nat → Nat) (hpat : ValidPattern b pi e)
    (j : Nat) (hj : j < b ^ k) :
    rangeSum (minDigitSeq b k pi e) 0 (2 * j + 1) = 1 + digitSum b (wG b k pi e) k j := by
  rw [rangeSum_succ_zero, minDigit_prefix_F b pi e hpat k j hj]
  have hxj : minDigitSeq b k pi e (2 * j) = 1 + digitVal b k pi j := by
    unfold minDigitSeq
    have hm : 2 * j % 2 = 0 := Nat.mul_mod_right 2 j
    have hd : 2 * j / 2 = j := Nat.mul_div_right j (by omega)
    simp only [hm, hd, ↓reduceIte, xVal]
  rw [hxj]
  -- Show `digitSum b (wF b k pi e) k j + digitVal b k pi j = digitSum b (wG b k pi e) k j`
  have hadd : ∀ m a, digitSum b (wF b k pi e) m a + digitVal b m pi a =
      digitSum b (wG b k pi e) m a := by
    intro m
    induction m with
    | zero => intro a; simp [digitSum, digitVal]
    | succ m ih =>
      intro a
      simp only [digitSum, digitVal, wG]
      rw [← ih (a / b), Nat.mul_add]
      omega
  rw [← hadd k j]; omega

/-! ### 3.2 Exact `b^(k-1)` Scaling of `pairDefect`, `keepOut`, and `purePairs` for Every `d ∣ b` -/

/-- Every entry of `minDigitSeq b k pi e` (`k ≥ 1`) has the exact same residue mod `b`
    (and hence mod every `d ∣ b`) as the periodic length-`2b` sequence `minDigitSeq b 1 pi e`. -/
theorem minDigit_mod_periodic (b k : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (idx : Nat) (hidx : idx < 2 * b ^ k) :
    minDigitSeq b k pi e idx % b = minDigitSeq b 1 pi e (idx % (2 * b)) % b := by
  have hb : 2 ≤ b := hpat.1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hidx_par : (idx % (2 * b)) % 2 = idx % 2 := by
    have hdvd : 2 ∣ 2 * b := ⟨b, rfl⟩
    exact Nat.mod_mod_of_dvd idx hdvd
  have hidx_div : (idx % (2 * b)) / 2 = (idx / 2) % b := by
    have h := Nat.div_add_mod idx (2 * b)
    have h2 := Nat.div_add_mod (idx / 2) b
    have h3 := Nat.div_add_mod idx 2
    have hlt : idx % (2 * b) < 2 * b := Nat.mod_lt idx (by omega)
    have hltb : (idx / 2) % b < b := Nat.mod_lt _ (by omega)
    -- `idx = 2 * (b * ((idx / 2) / b) + (idx / 2) % b) + idx % 2 = (2*b) * ((idx/2)/b) + (2 * ((idx/2)%b) + idx%2)`
    have hmod_eq : idx % (2 * b) = 2 * ((idx / 2) % b) + idx % 2 := by
      have e2b : 2 * b * ((idx / 2) / b) = 2 * (b * ((idx / 2) / b)) := Nat.mul_assoc 2 b _
      have hexp : idx = 2 * b * ((idx / 2) / b) + (2 * ((idx / 2) % b) + idx % 2) := by omega
      calc idx % (2 * b)
          = (2 * b * ((idx / 2) / b) + (2 * ((idx / 2) % b) + idx % 2)) % (2 * b) :=
              congrArg (· % (2 * b)) hexp
        _ = (2 * ((idx / 2) % b) + idx % 2) % (2 * b) := Nat.mul_add_mod _ _ _
        _ = 2 * ((idx / 2) % b) + idx % 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmod_eq]; omega
  unfold minDigitSeq
  rw [hidx_par, hidx_div]
  by_cases hev : idx % 2 = 0
  · simp only [hev, ↓reduceIte, xVal, digitVal, Nat.zero_add, Nat.mul_zero]
    have h1 : 1 + (b * digitVal b m pi (idx / 2 / b) + pi (idx / 2 % b)) =
        b * digitVal b m pi (idx / 2 / b) + (1 + pi (idx / 2 % b)) := by omega
    have h2 : (idx / 2 % b) % b = idx / 2 % b := Nat.mod_mod _ _
    rw [h1, h2, Nat.mul_add_mod]
  · simp only [hev, ↓reduceIte, yVal]
    have h2 : (idx / 2 % b) % b = idx / 2 % b := Nat.mod_mod _ _
    rw [h2]
    by_cases hlast : idx / 2 % b = b - 1
    · simp only [hlast, ↓reduceIte, Nat.mul_mod_right]
    · simp only [hlast, ↓reduceIte, digitVal, Nat.mul_zero, Nat.sub_zero]
      have hq : idx / 2 / b < b ^ m := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
        rw [Nat.pow_succ] at hidx; omega)
      have hdv := digitVal_lt b pi e hpat m (idx / 2 / b) hq
      have he := hpat.2.2.2.2.1 (idx / 2 % b) (by have := Nat.mod_lt (idx / 2) (by omega : 0 < b); omega)
      have hpow : b ^ (m + 1) = b * b ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsub1 : 2 * b ^ (m + 1) - (b - e (idx / 2 % b)) - b * digitVal b m pi (idx / 2 / b) =
          b * (2 * b ^ m - 1 - digitVal b m pi (idx / 2 / b)) + e (idx / 2 % b) := by
        have hsum : b * (2 * b ^ m - 1 - digitVal b m pi (idx / 2 / b)) + b +
            b * digitVal b m pi (idx / 2 / b) = 2 * b ^ (m + 1) := by
          have hs : (2 * b ^ m - 1 - digitVal b m pi (idx / 2 / b)) + 1 + digitVal b m pi (idx / 2 / b) =
              2 * b ^ m := by omega
          calc b * (2 * b ^ m - 1 - digitVal b m pi (idx / 2 / b)) + b + b * digitVal b m pi (idx / 2 / b)
              = b * ((2 * b ^ m - 1 - digitVal b m pi (idx / 2 / b)) + 1 + digitVal b m pi (idx / 2 / b)) := by
                  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
            _ = b * (2 * b ^ m) := by rw [hs]
            _ = 2 * b ^ (m + 1) := by rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
        omega
      have hsub2 : 2 * b ^ 1 - (b - e (idx / 2 % b)) = b + e (idx / 2 % b) := by
        rw [Nat.pow_one]; omega
      rw [hsub1, hsub2, Nat.mul_add_mod, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]

/-- Every full `b`-block of `minDigitSeq b k pi e` (`k ≥ 1`) sums to `0 mod b`. -/
theorem minDigit_prefix_block_mod_b (b k : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (q : Nat) (hq : q ≤ b ^ (k - 1)) :
    rangeSum (minDigitSeq b k pi e) 0 (2 * (b * q)) % b = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel] at hq
  rw [minDigit_prefix_F_mul b m pi e hpat q hq]
  have e2 : q * (2 * (b - 1) * b ^ (m + 1)) = b * (q * (2 * (b - 1) * b ^ m)) := by
    rw [Nat.pow_succ]
    calc q * (2 * (b - 1) * (b ^ m * b))
        = q * (2 * (b - 1) * b ^ m * b) := by rw [← Nat.mul_assoc (2 * (b - 1))]
      _ = q * (b * (2 * (b - 1) * b ^ m)) := by rw [Nat.mul_comm _ b]
      _ = b * (q * (2 * (b - 1) * b ^ m)) := Nat.mul_left_comm q b _
  rw [e2, ← Nat.mul_add, Nat.mul_mod_right]

/-- Prefix sums of `minDigitSeq b k pi e` (`k ≥ 1`) are periodic mod `b` with period `2b`. -/
theorem minDigit_prefix_mod_periodic (b k : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    ∀ idx, idx ≤ 2 * b ^ k →
      rangeSum (minDigitSeq b k pi e) 0 idx % b =
        rangeSum (minDigitSeq b 1 pi e) 0 (idx % (2 * b)) % b := by
  have hb : 2 ≤ b := hpat.1
  intro idx hidx
  let q := idx / (2 * b)
  let r := idx % (2 * b)
  have hqr : (2 * b) * q + r = idx := Nat.div_add_mod idx (2 * b)
  have hq_le : q ≤ b ^ (k - 1) := by
    have hpow : 2 * b ^ k = (2 * b) * b ^ (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      calc 2 * (b ^ m * b) = 2 * (b * b ^ m) := by rw [Nat.mul_comm (b ^ m) b]
        _ = 2 * b * b ^ m := (Nat.mul_assoc 2 b _).symm
    have h1 : (2 * b) * q ≤ (2 * b) * b ^ (k - 1) := by omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hq_eq : 2 * b * q = 2 * (b * q) := Nat.mul_assoc 2 b q
  have hblk0 : rangeSum (minDigitSeq b k pi e) 0 (2 * b * q) % b = 0 := by
    rw [hq_eq]; exact minDigit_prefix_block_mod_b b k hk pi e hpat q hq_le
  have hstep : ∀ t, 2 * b * q + t ≤ 2 * b ^ k → t < 2 * b →
      rangeSum (minDigitSeq b k pi e) 0 (2 * b * q + t) % b =
        rangeSum (minDigitSeq b 1 pi e) 0 t % b := by
    intro t
    induction t with
    | zero =>
      intro _ _
      simp only [Nat.add_zero, rangeSum, Nat.zero_mod]
      exact hblk0
    | succ t ih =>
      intro hle hlt
      rw [← Nat.add_assoc, rangeSum_succ_zero, rangeSum_succ_zero]
      rw [Nat.add_mod, Nat.add_mod (rangeSum (minDigitSeq b 1 pi e) 0 t)]
      rw [ih (by omega) (by omega)]
      have hmod := minDigit_mod_periodic b k hk pi e hpat (2 * b * q + t) (by omega)
      have hrem : (2 * b * q + t) % (2 * b) = t := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hrem] at hmod
      rw [hmod]
  have hres := hstep r (by omega) (Nat.mod_lt idx (by omega))
  rwa [hqr] at hres

/-- **Theorem 3d (`minDigit_defect_period_scale`):**
    For EVERY `b ≥ 2, k ≥ 1`, valid `(π, e)`, and EVERY divisor `d ∣ b` (`d ≥ 1`):
    `keepOut`, `movArr`, `movTotal`, `purePairs`, and `pairDefect` all scale by **exact `b^(k-1)`**:
      `pairDefect d (2 * b^k) (minDigitSeq b k pi e) = b^(k-1) * pairDefect d (2 * b) (minDigitSeq b 1 pi e)`. -/
theorem minDigit_defect_period_scale (b k d : Nat) (hk : 1 ≤ k) (_hd : 1 ≤ d) (hdb : d ∣ b)
    (pi e : Nat → Nat) (hpat : ValidPattern b pi e) :
    keepOut d (2 * b ^ k) (minDigitSeq b k pi e) =
      b ^ (k - 1) * keepOut d (2 * b) (minDigitSeq b 1 pi e) ∧
    movArr d (2 * b ^ k) (minDigitSeq b k pi e) =
      b ^ (k - 1) * movArr d (2 * b) (minDigitSeq b 1 pi e) ∧
    movTotal d (2 * b ^ k) (minDigitSeq b k pi e) =
      b ^ (k - 1) * movTotal d (2 * b) (minDigitSeq b 1 pi e) ∧
    purePairs d (2 * b ^ k) (minDigitSeq b k pi e) =
      b ^ (k - 1) * purePairs d (2 * b) (minDigitSeq b 1 pi e) ∧
    pairDefect d (2 * b ^ k) (minDigitSeq b k pi e) =
      b ^ (k - 1) * pairDefect d (2 * b) (minDigitSeq b 1 pi e) := by
  have hb : 2 ≤ b := hpat.1
  have hmod_d : ∀ x y, x % b = y % b → x % d = y % d := by
    intro x y hxy
    rw [← Nat.mod_mod_of_dvd x hdb, ← Nat.mod_mod_of_dvd y hdb, hxy]
  have hpow : 2 * b ^ k = b ^ (k - 1) * (2 * b) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (b ^ m), Nat.mul_assoc]
  -- Helper: summing a `2b`-periodic function over `M * (2b)` equals `M * sumTo g (2b)`.
  have hper_sum : ∀ (f g : Nat → Nat) (M : Nat),
      (∀ q r, q < M → r < 2 * b → f (q * (2 * b) + r) = g r) →
      sumTo f (M * (2 * b)) = M * sumTo g (2 * b) := by
    intro f g M hfg
    induction M with
    | zero => simp [sumTo]
    | succ M ih =>
      rw [Nat.add_mul, Nat.one_mul, sumTo_split, ih (fun q r hq hr => hfg q r (by omega) hr)]
      have hblk : sumTo (fun i => f (M * (2 * b) + i)) (2 * b) = sumTo g (2 * b) := by
        apply sumTo_ext; intro r hr; exact hfg M r (by omega) hr
      rw [hblk, Nat.add_mul, Nat.one_mul]
  have hval_eq : ∀ q r, q < b ^ (k - 1) → r < 2 * b →
      minDigitSeq b k pi e (q * (2 * b) + r) % d = minDigitSeq b 1 pi e r % d := by
    intro q r hq hr
    apply hmod_d
    have hlt : q * (2 * b) + r < 2 * b ^ k := by
      have h1 : (q + 1) * (2 * b) ≤ b ^ (k - 1) * (2 * b) := Nat.mul_le_mul_right (2 * b) hq
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hm := minDigit_mod_periodic b k hk pi e hpat (q * (2 * b) + r) hlt
    have hrem : (q * (2 * b) + r) % (2 * b) = r := by
      rw [Nat.mul_comm q (2 * b), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rwa [hrem] at hm
  have hpre_eq : ∀ q r, q < b ^ (k - 1) → r ≤ 2 * b →
      rangeSum (minDigitSeq b k pi e) 0 (q * (2 * b) + r) % d =
        rangeSum (minDigitSeq b 1 pi e) 0 r % d := by
    intro q r hq hr
    apply hmod_d
    have hle : q * (2 * b) + r ≤ 2 * b ^ k := by
      have h1 : (q + 1) * (2 * b) ≤ b ^ (k - 1) * (2 * b) := Nat.mul_le_mul_right (2 * b) hq
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hm := minDigit_prefix_mod_periodic b k hk pi e hpat (q * (2 * b) + r) hle
    by_cases hlt : r < 2 * b
    · have hrem : (q * (2 * b) + r) % (2 * b) = r := by
        rw [Nat.mul_comm q (2 * b), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rwa [hrem] at hm
    · have hreq : r = 2 * b := by omega
      subst hreq
      have hrem : (q * (2 * b) + 2 * b) % (2 * b) = 0 := by
        have : q * (2 * b) + 2 * b = (q + 1) * (2 * b) := by rw [Nat.add_mul, Nat.one_mul]
        rw [this, Nat.mul_mod_left]
      rw [hrem] at hm
      have h2b0 : rangeSum (minDigitSeq b 1 pi e) 0 (2 * b) % b = 0 := by
        have h1 := minDigit_prefix_block_mod_b b 1 (by omega) pi e hpat 1 (by simp)
        simpa [Nat.mul_one] using h1
      rw [hm, h2b0]; simp [rangeSum]
  have hko : keepOut d (2 * b ^ k) (minDigitSeq b k pi e) =
      b ^ (k - 1) * keepOut d (2 * b) (minDigitSeq b 1 pi e) := by
    unfold keepOut; rw [hpow]
    apply hper_sum
    intro q r hq hr
    rw [hpre_eq q r hq (by omega), hval_eq q r hq hr]
  have hma : movArr d (2 * b ^ k) (minDigitSeq b k pi e) =
      b ^ (k - 1) * movArr d (2 * b) (minDigitSeq b 1 pi e) := by
    unfold movArr; rw [hpow]
    apply hper_sum
    intro q r hq hr
    have e1 : q * (2 * b) + r + 1 = q * (2 * b) + (r + 1) := by omega
    rw [e1, hpre_eq q r hq (by omega), hpre_eq q (r + 1) hq (by omega)]
  have hmt : movTotal d (2 * b ^ k) (minDigitSeq b k pi e) =
      b ^ (k - 1) * movTotal d (2 * b) (minDigitSeq b 1 pi e) := by
    unfold movTotal; rw [hpow]
    apply hper_sum
    intro q r hq hr
    rw [hval_eq q r hq hr]
  have hpp : purePairs d (2 * b ^ k) (minDigitSeq b k pi e) =
      b ^ (k - 1) * purePairs d (2 * b) (minDigitSeq b 1 pi e) := by
    unfold purePairs; rw [hpow]
    apply hper_sum
    intro q r hq hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.add_zero]
      -- At `r = 0`: RHS has `¬(1 ≤ 0)`, and LHS if `q > 0` has previous element `y_{bq - 1} ≡ 0 mod d`!
      by_cases hq0 : q = 0
      · subst hq0; simp
      · have hprev_mod : minDigitSeq b k pi e (q * (2 * b) - 1) % d = 0 := by
          have eprev : q * (2 * b) - 1 = (q - 1) * (2 * b) + (2 * b - 1) := by
            have : (q - 1) * (2 * b) + 2 * b = q * (2 * b) := by
              have hq1 : (q - 1) + 1 = q := by omega
              calc (q - 1) * (2 * b) + 2 * b = (q - 1) * (2 * b) + 1 * (2 * b) := by rw [Nat.one_mul]
                _ = ((q - 1) + 1) * (2 * b) := (Nat.add_mul _ _ _).symm
                _ = q * (2 * b) := by rw [hq1]
            omega
          rw [eprev, hval_eq (q - 1) (2 * b - 1) (by omega) (by omega)]
          apply mod_eq_zero_of_dvd hdb
          unfold minDigitSeq
          have hm1 : (2 * b - 1) % 2 ≠ 0 := by omega
          have hd1 : (2 * b - 1) / 2 = b - 1 := by omega
          simp only [hm1, hd1, ↓reduceIte, yVal, Nat.mod_eq_of_lt (by omega : b - 1 < b),
            Nat.mul_mod_right]
        simp [hprev_mod]
    · have hr1 : 1 ≤ r := by omega
      have hqr1 : 1 ≤ q * (2 * b) + r := by omega
      have e_sub : q * (2 * b) + r - 1 = q * (2 * b) + (r - 1) := by omega
      have e_add : q * (2 * b) + r + 1 = q * (2 * b) + (r + 1) := by omega
      rw [e_sub, e_add, hpre_eq q (r - 1) hq (by omega), hval_eq q (r - 1) hq (by omega),
          hval_eq q r hq hr, hpre_eq q (r + 1) hq (by omega)]
      simp [hr1, hqr1]
  have hdef : pairDefect d (2 * b ^ k) (minDigitSeq b k pi e) =
      b ^ (k - 1) * pairDefect d (2 * b) (minDigitSeq b 1 pi e) := by
    unfold pairDefect movExcess
    rw [hko, hmt, hma]
    have hmul_sub : b ^ (k - 1) * (movTotal d (2 * b) (minDigitSeq b 1 pi e) -
        2 * movArr d (2 * b) (minDigitSeq b 1 pi e)) =
        b ^ (k - 1) * movTotal d (2 * b) (minDigitSeq b 1 pi e) -
        2 * (b ^ (k - 1) * movArr d (2 * b) (minDigitSeq b 1 pi e)) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_left_comm (b ^ (k - 1)) 2]
    rw [Nat.mul_add, hmul_sub, Nat.mul_left_comm (b ^ (k - 1)) 2]
  exact ⟨hko, hma, hmt, hpp, hdef⟩

/-! ### 3.3 Exact `K_out` and Zero-Defect Characterizations (Single-Level IFF & Full Tower) -/

/-- Exact `keepOut` at `q = b`: `keepOut b (2 * b^k) = 0 ↔ (d* + prefPE pi e d*) % b = 0`
    where `pi d* = b - 1`. -/
theorem minDigit_keepOut_b_iff (b k dstar : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (hdstar : dstar < b) (hpid : pi dstar = b - 1) :
    keepOut b (2 * b ^ k) (minDigitSeq b k pi e) = 0 ↔ (dstar + prefPE pi e dstar) % b = 0 := by
  have hb : 2 ≤ b := hpat.1
  have hsc := (minDigit_defect_period_scale b k b hk (by omega) (Nat.dvd_refl b) pi e hpat).1
  have hpow_pos : 1 ≤ b ^ (k - 1) := pow_pos_of_ge2 b (k - 1) hb
  -- Reduce to `k = 1`: in `minDigitSeq b 1 pi e` (length `2b`), the ONLY multiples of `b` are
  -- `idx = 2 * dstar` (value `b`, prefix `wF b 1 pi e dstar ≡ dstar + prefPE dstar mod b`)
  -- and `idx = 2 * b - 1` (value `2 * b`, prefix `G_1(b - 1) ≡ 0 mod b`)!
  have hko1 : keepOut b (2 * b) (minDigitSeq b 1 pi e) =
      if (dstar + prefPE pi e dstar) % b = 0 then 0 else 1 := by
    -- Compute each term `i < 2b` of `keepOut`
    have hterm : ∀ i, i < 2 * b →
        (if rangeSum (minDigitSeq b 1 pi e) 0 i % b ≠ 0 ∧ minDigitSeq b 1 pi e i % b = 0
         then 1 else 0) =
        if i = 2 * dstar ∧ (dstar + prefPE pi e dstar) % b ≠ 0 then 1 else 0 := by
      intro i hi
      by_cases hev : i % 2 = 0
      · let d := i / 2
        have hd : d < b := by omega
        have hi_eq : i = 2 * d := by omega
        have hval : minDigitSeq b 1 pi e i = 1 + pi d := by
          unfold minDigitSeq; simp only [hev, ↓reduceIte, xVal, digitVal, Nat.zero_add, Nat.mul_zero]
          have : d % b = d := Nat.mod_eq_of_lt hd
          rw [this]
        have hpi_lt : pi d < b := hpat.2.1 d hd
        by_cases hdd : d = dstar
        · subst hdd
          have hval0 : minDigitSeq b 1 pi e i % b = 0 := by
            rw [hval, hpid]; have : 1 + (b - 1) = b := by omega
            rw [this, Nat.mod_self]
          have hpre : rangeSum (minDigitSeq b 1 pi e) 0 i % b = (d + prefPE pi e d) % b := by
            rw [hi_eq, minDigit_prefix_F b pi e hpat 1 d (by rw [Nat.pow_one]; exact hd)]
            simp only [digitSum, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hd, wF, Nat.pow_one]
            have e : d * (2 * b - b + 1) + prefPE pi e d = d * b + (d + prefPE pi e d) := by
              have : 2 * b - b + 1 = b + 1 := by omega
              rw [this, Nat.mul_add, Nat.mul_one]; omega
            rw [e, Nat.mul_comm d b, Nat.mul_add_mod]
          rw [hval0, hpre, hi_eq]; simp
        · have hne : pi d ≠ b - 1 := fun hc => hdd (hpat.2.2.1 d dstar hd hdstar (by rw [hc, hpid]))
          have hval_ne : minDigitSeq b 1 pi e i % b ≠ 0 := by
            rw [hval, Nat.mod_eq_of_lt (by omega)]; omega
          have hi_ne : i ≠ 2 * dstar := by omega
          simp [hval_ne, hi_ne]
      · let d := i / 2
        have hd : d < b := by omega
        have hi_eq : i = 2 * d + 1 := by omega
        have hi_ne : i ≠ 2 * dstar := by omega
        by_cases hlast : d = b - 1
        · have htot0 : rangeSum (minDigitSeq b 1 pi e) 0 (2 * b) % b = 0 := by
            have h1 := minDigit_prefix_block_mod_b b 1 (by omega) pi e hpat 1 (by simp)
            simpa [Nat.mul_one] using h1
          have h2b : 2 * b = i + 1 := by omega
          have hval_last : minDigitSeq b 1 pi e i = 2 * b := by
            unfold minDigitSeq
            have hd_eq : i / 2 = b - 1 := hlast
            simp only [hev, ↓reduceIte, hd_eq, yVal, Nat.mod_eq_of_lt (by omega : b - 1 < b)]
            exact Nat.mul_comm b 2
          have hstep : rangeSum (minDigitSeq b 1 pi e) 0 (2 * b) =
              rangeSum (minDigitSeq b 1 pi e) 0 i + 2 * b := by
            calc rangeSum (minDigitSeq b 1 pi e) 0 (2 * b)
                = rangeSum (minDigitSeq b 1 pi e) 0 (i + 1) := congrArg _ h2b
              _ = rangeSum (minDigitSeq b 1 pi e) 0 i + minDigitSeq b 1 pi e i := rangeSum_succ_zero _ _
              _ = rangeSum (minDigitSeq b 1 pi e) 0 i + 2 * b := by rw [hval_last]
          have hpre0 : rangeSum (minDigitSeq b 1 pi e) 0 i % b = 0 := by
            rw [hstep, Nat.add_mod, Nat.mul_mod_left 2 b, Nat.add_zero, Nat.mod_mod] at htot0
            exact htot0
          simp [hpre0, hi_ne]
        · have he := hpat.2.2.2.2.1 d (by omega)
          have hval : minDigitSeq b 1 pi e i = b + e d := by
            unfold minDigitSeq
            have hd_mod : (i / 2) % b = d := Nat.mod_eq_of_lt hd
            have hne : d ≠ b - 1 := hlast
            simp only [hev, ↓reduceIte, yVal, hd_mod, hne, digitVal, Nat.mul_zero, Nat.sub_zero,
              Nat.zero_add, Nat.pow_one]
            omega
          have hval_ne : minDigitSeq b 1 pi e i % b ≠ 0 := by
            rw [hval, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt he.2]
            omega
          simp [hval_ne, hi_ne]
    unfold keepOut
    rw [sumTo_ext _ _ (2 * b) hterm]
    have hind : ∀ N, 2 * dstar < N →
        sumTo (fun i => if i = 2 * dstar ∧ (dstar + prefPE pi e dstar) % b ≠ 0 then 1 else 0) N =
          if (dstar + prefPE pi e dstar) % b = 0 then 0 else 1 := by
      intro N
      induction N with
      | zero => intro h; omega
      | succ M ih =>
        intro hlt
        simp only [sumTo]
        by_cases hM : M = 2 * dstar
        · subst hM
          have hzero : sumTo (fun i => if i = 2 * dstar ∧ (dstar + prefPE pi e dstar) % b ≠ 0
              then 1 else 0) (2 * dstar) = 0 := by
            have hz : sumTo (fun i => if i = 2 * dstar ∧ (dstar + prefPE pi e dstar) % b ≠ 0
                then 1 else 0) (2 * dstar) = sumTo (fun _ => 0) (2 * dstar) := by
              apply sumTo_ext; intro i hi; simp [show i ≠ 2 * dstar by omega]
            rw [hz, sumTo_const, Nat.mul_zero]
          rw [hzero, Nat.zero_add]
          by_cases hp : (dstar + prefPE pi e dstar) % b = 0 <;> simp [hp]
        · rw [ih (by omega)]
          simp [hM]
    exact hind (2 * b) (by omega)
  rw [hsc, hko1]
  by_cases h0 : (dstar + prefPE pi e dstar) % b = 0
  · simp [h0]
  · simp [h0]
    intro hb0; omega

/-- **Theorem 3e (`minDigit_keepOut_pow_zero` — All-Powers `K_out(b^r) = 0` for Balanced Patterns):**
    Whenever `d* + prefPE pi e d* = d* * b` (satisfied by ALL 9 of `PATTERNS[3..14]` and ALL
    `b!` zero-defect patterns), EVERY keeping element mod `b^r` sits at colour `0 (mod b^r)`, i.e.,
      `keepOut (b ^ r) (2 * b ^ k) (minDigitSeq b k pi e) = 0` for EVERY `1 ≤ r ≤ k` simultaneously! -/
theorem minDigit_keepOut_pow_zero (b k r dstar : Nat) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (pi e : Nat → Nat) (hpat : ValidPattern b pi e) (hdstar : dstar < b) (hpid : pi dstar = b - 1)
    (hbal : dstar + prefPE pi e dstar = dstar * b) :
    keepOut (b ^ r) (2 * b ^ k) (minDigitSeq b k pi e) = 0 := by
  have hb : 2 ≤ b := hpat.1
  have hbr_pos : 1 ≤ b ^ r := pow_pos_of_ge2 b r hb
  have hzero : keepOut (b ^ r) (2 * b ^ k) (minDigitSeq b k pi e) = sumTo (fun _ => 0) (2 * b ^ k) := by
    unfold keepOut
    apply sumTo_ext
    intro i hi
    by_cases hval0 : minDigitSeq b k pi e i % b ^ r = 0
    · have hpre0 : rangeSum (minDigitSeq b k pi e) 0 i % b ^ r = 0 := by
        let j := i / 2
        have hj : j < b ^ k := by omega
        by_cases hev : i % 2 = 0
        · have hi_eq : i = 2 * j := by omega
          have hx0 : (1 + digitVal b k pi j) % b ^ r = 0 := by
            have hseq : minDigitSeq b k pi e i = 1 + digitVal b k pi j := by
              unfold minDigitSeq; simp only [hev, ↓reduceIte, xVal]; rfl
            rwa [← hseq]
          have hwF_dstar : wF b k pi e dstar % b ^ k = 0 := by
            unfold wF
            have hbk : b ≤ b ^ k := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
              rw [Nat.pow_succ]
              have := pow_pos_of_ge2 b m hb
              have : 1 * b ≤ b ^ m * b := Nat.mul_le_mul_right b this
              omega
            have heq : dstar * (2 * b ^ k - b + 1) + prefPE pi e dstar = dstar * (2 * b ^ k) := by
              have h1 : dstar * (2 * b ^ k - b + 1) + dstar * b =
                  dstar * (2 * b ^ k) + dstar := by
                have h2 : (2 * b ^ k - b + 1) + b = 2 * b ^ k + 1 := by omega
                calc dstar * (2 * b ^ k - b + 1) + dstar * b
                    = dstar * ((2 * b ^ k - b + 1) + b) := (Nat.mul_add _ _ _).symm
                  _ = dstar * (2 * b ^ k + 1) := by rw [h2]
                  _ = dstar * (2 * b ^ k) + dstar := by rw [Nat.mul_add, Nat.mul_one]
              omega
            rw [heq, ← Nat.mul_assoc]
            exact Nat.mul_mod_left (dstar * 2) (b ^ k)
          have hwF_dstar_r : ∀ t, t ≤ k → wF b k pi e dstar % b ^ t = 0 := by
            intro t ht
            obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ht
            have hdvd : b ^ t ∣ b ^ k := ⟨b ^ c, by rw [hc, Nat.pow_add]⟩
            exact mod_eq_zero_of_dvd hdvd hwF_dstar
          have hind : ∀ t m a, t ≤ m → m ≤ k →
              (1 + digitVal b m pi a) % b ^ t = 0 →
              digitSum b (wF b k pi e) m a % b ^ t = 0 := by
            intro t
            induction t with
            | zero => intro m a _ _ _; simp [Nat.pow_zero, Nat.mod_one]
            | succ t ih =>
              intro m a htm hmk h1
              obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
              have hmodb : (1 + digitVal b (m' + 1) pi a) % b = 0 := by
                have hdvd : b ∣ b ^ (t + 1) := ⟨b ^ t, by rw [Nat.pow_succ, Nat.mul_comm]⟩
                exact mod_eq_zero_of_dvd hdvd h1
              have har : a % b < b := Nat.mod_lt a (by omega)
              have hpi_lt : pi (a % b) < b := hpat.2.1 _ har
              simp only [digitVal] at hmodb h1
              have hpi_eq : 1 + pi (a % b) = b := by
                have e : 1 + (b * digitVal b m' pi (a / b) + pi (a % b)) =
                    b * digitVal b m' pi (a / b) + (1 + pi (a % b)) := by omega
                rw [e, Nat.mul_add_mod] at hmodb
                by_cases hlt : 1 + pi (a % b) < b
                · rw [Nat.mod_eq_of_lt hlt] at hmodb; omega
                · omega
              have ha_dstar : a % b = dstar :=
                hpat.2.2.1 (a % b) dstar har hdstar (by omega)
              have hstep : 1 + (b * digitVal b m' pi (a / b) + pi (a % b)) =
                  b * (1 + digitVal b m' pi (a / b)) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [hstep, Nat.pow_succ, Nat.mul_comm (b ^ t) b] at h1
              have h1' : (1 + digitVal b m' pi (a / b)) % b ^ t = 0 := by
                have hm := Nat.mul_mod_mul_left b (1 + digitVal b m' pi (a / b)) (b ^ t)
                rw [h1] at hm
                by_cases hok : (1 + digitVal b m' pi (a / b)) % b ^ t = 0
                · exact hok
                · exfalso
                  have : 0 < b * ((1 + digitVal b m' pi (a / b)) % b ^ t) :=
                    Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hok)
                  omega
              have ih_res := ih m' (a / b) (by omega) (by omega) h1'
              simp only [digitSum, ha_dstar]
              have hterm1 : (b * digitSum b (wF b k pi e) m' (a / b)) % b ^ (t + 1) = 0 := by
                rw [Nat.pow_succ, Nat.mul_comm (b ^ t) b, Nat.mul_mod_mul_left, ih_res, Nat.mul_zero]
              have hterm2 : wF b k pi e dstar % b ^ (t + 1) = 0 := hwF_dstar_r (t + 1) (by omega)
              rw [Nat.add_mod, hterm1, hterm2]; simp
          rw [hi_eq, minDigit_prefix_F b pi e hpat k j hj]
          exact hind r k j hrk (Nat.le_refl k) hx0
        · have hi_eq : i = 2 * j + 1 := by omega
          have hy0 : yVal b k pi e j % b ^ r = 0 := by
            have hseq : minDigitSeq b k pi e i = yVal b k pi e j := by
              unfold minDigitSeq; simp only [hev, ↓reduceIte]; rfl
            rwa [← hseq]
          have hwG_last : wG b k pi e (b - 1) = (b - 1) * (2 * b ^ k) + (b - 1) := by
            unfold wG wF prefPE
            have hpe : sumTo (fun u => pi u + e u) (b - 1) + pi (b - 1) = b * (b - 1) := by
              rw [sumTo_add]
              have hpi_b : sumTo pi (b - 1) + pi (b - 1) = sumTo pi b := by
                have hb1 : sumTo pi b = sumTo pi ((b - 1) + 1) := congrArg (sumTo pi) (by omega)
                rw [hb1, sumTo]
              have htot := validPattern_sum_pi_e b pi e hpat
              omega
            have hbk : b ≤ 2 * b ^ k := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
              rw [Nat.pow_succ]
              have := pow_pos_of_ge2 b m hb
              have : 1 * b ≤ b ^ m * b := Nat.mul_le_mul_right b this
              omega
            have h1 : (b - 1) * (2 * b ^ k - b + 1) + b * (b - 1) =
                (b - 1) * (2 * b ^ k) + (b - 1) := by
              have h2 : (2 * b ^ k - b + 1) + b = 2 * b ^ k + 1 := by omega
              calc (b - 1) * (2 * b ^ k - b + 1) + b * (b - 1)
                  = (b - 1) * (2 * b ^ k - b + 1) + (b - 1) * b := by rw [Nat.mul_comm b (b - 1)]
                _ = (b - 1) * ((2 * b ^ k - b + 1) + b) := (Nat.mul_add _ _ _).symm
                _ = (b - 1) * (2 * b ^ k + 1) := by rw [h2]
                _ = (b - 1) * (2 * b ^ k) + (b - 1) := by rw [Nat.mul_add, Nat.mul_one]
            omega
          have hind : ∀ t m a, t ≤ m → m ≤ k → a < b ^ m →
              yVal b m pi e a % b ^ t = 0 →
              (1 + digitSum b (wG b k pi e) m a) % b ^ t = 0 := by
            intro t
            induction t with
            | zero => intro m a _ _ _ _; simp [Nat.pow_zero, Nat.mod_one]
            | succ t ih =>
              intro m a htm hmk ha hy
              obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
              have haq : a / b < b ^ m' := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
                rw [Nat.pow_succ] at ha; exact ha)
              have ha_last : a % b = b - 1 := by
                by_cases hok : a % b = b - 1
                · exact hok
                · exfalso
                  have hmodb : yVal b (m' + 1) pi e a % b = 0 := by
                    have hdvd : b ∣ b ^ (t + 1) := ⟨b ^ t, by rw [Nat.pow_succ, Nat.mul_comm]⟩
                    exact mod_eq_zero_of_dvd hdvd hy
                  have har : a % b < b := Nat.mod_lt a (by omega)
                  have hea := hpat.2.2.2.2.1 (a % b) (by omega)
                  have hdv := digitVal_lt b pi e hpat m' (a / b) haq
                  have hpow : b ^ (m' + 1) = b * b ^ m' := by rw [Nat.pow_succ, Nat.mul_comm]
                  simp only [yVal, hok, ↓reduceIte] at hmodb
                  have hsub : 2 * b ^ (m' + 1) - (b - e (a % b)) - b * digitVal b m' pi (a / b) =
                      b * (2 * b ^ m' - 1 - digitVal b m' pi (a / b)) + e (a % b) := by
                    have hsum : b * (2 * b ^ m' - 1 - digitVal b m' pi (a / b)) + b +
                        b * digitVal b m' pi (a / b) = 2 * b ^ (m' + 1) := by
                      have hs : (2 * b ^ m' - 1 - digitVal b m' pi (a / b)) + 1 +
                          digitVal b m' pi (a / b) = 2 * b ^ m' := by omega
                      calc b * (2 * b ^ m' - 1 - digitVal b m' pi (a / b)) + b + b * digitVal b m' pi (a / b)
                          = b * ((2 * b ^ m' - 1 - digitVal b m' pi (a / b)) + 1 +
                              digitVal b m' pi (a / b)) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
                        _ = b * (2 * b ^ m') := by rw [hs]
                        _ = 2 * b ^ (m' + 1) := by rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
                    omega
                  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hea.2] at hmodb
                  omega
              simp only [yVal, ha_last, ↓reduceIte] at hy
              rw [Nat.pow_succ, Nat.mul_comm (b ^ t) b] at hy
              have hy' : yVal b m' pi e (a / b) % b ^ t = 0 := by
                have hm := Nat.mul_mod_mul_left b (yVal b m' pi e (a / b)) (b ^ t)
                rw [hy] at hm
                by_cases hok : yVal b m' pi e (a / b) % b ^ t = 0
                · exact hok
                · exfalso
                  have : 0 < b * (yVal b m' pi e (a / b) % b ^ t) :=
                    Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hok)
                  omega
              have ih_res := ih m' (a / b) (by omega) (by omega) haq hy'
              simp only [digitSum, ha_last, hwG_last]
              have e1 : 1 + (b * digitSum b (wG b k pi e) m' (a / b) +
                  ((b - 1) * (2 * b ^ k) + (b - 1))) =
                  b * (1 + digitSum b (wG b k pi e) m' (a / b)) + (b - 1) * (2 * b ^ k) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [e1]
              have ht1 : (b * (1 + digitSum b (wG b k pi e) m' (a / b))) % b ^ (t + 1) = 0 := by
                rw [Nat.pow_succ, Nat.mul_comm (b ^ t) b, Nat.mul_mod_mul_left, ih_res, Nat.mul_zero]
              have ht2 : ((b - 1) * (2 * b ^ k)) % b ^ (t + 1) = 0 := by
                obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (by omega : t + 1 ≤ k)
                have hdvd : b ^ (t + 1) ∣ b ^ k := ⟨b ^ c, by rw [hc, Nat.pow_add]⟩
                exact mod_eq_zero_of_dvd hdvd (by rw [← Nat.mul_assoc]; exact Nat.mul_mod_left _ (b ^ k))
              rw [Nat.add_mod, ht1, ht2]; simp
          rw [hi_eq, minDigit_prefix_G b k pi e hpat j hj]
          exact hind r k j hrk (Nat.le_refl k) hj hy0
      simp [hpre0]
    · simp [hval0]
  rw [hzero, sumTo_const, Nat.mul_zero]

/-- **Theorem 3f (`minDigit_zero_defect_b_iff` — EXACT `q = b` `IFF` + Divisor Heredity):**
    For EVERY `b ≥ 2, k ≥ 1`, valid `(π, e)` with `π d* = b - 1`:
      `pairDefect b (2 * b^k) (minDigitSeq b k pi e) = 0`
    **IF AND ONLY IF**
      `(∀ d < d*, π d + e d = b - 1) ∧ (∀ d, d* ≤ d → d < b - 1 → e d + π (d + 1) = b - 1)`.
    And whenever this holds, for EVERY divisor `d ∣ b` (`2 ≤ d`), `minDigitSeq b k pi e` has
    `pairDefect d (2 * b^k) = 0`, exact `AtomQ d` factorization, and
    `8 d · S ≤ (3 d + 1)(2 b^k)² + 4 d (2 b^k)`! -/
theorem minDigit_zero_defect_b_iff (b k dstar : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) (hdstar : dstar < b) (hpid : pi dstar = b - 1) :
    pairDefect b (2 * b ^ k) (minDigitSeq b k pi e) = 0 ↔
      (∀ d, d < dstar → pi d + e d = b - 1) ∧
      (∀ d, dstar ≤ d → d < b - 1 → e d + pi (d + 1) = b - 1) := by
  have hb : 2 ≤ b := hpat.1
  have hsc := (minDigit_defect_period_scale b k b hk (by omega) (Nat.dvd_refl b) pi e hpat).2.2.2.2
  have hpow_pos : 1 ≤ b ^ (k - 1) := pow_pos_of_ge2 b (k - 1) hb
  -- Reduce to `k = 1`: `pairDefect b (2 * b) (minDigitSeq b 1 pi e) = 0`!
  have hred : pairDefect b (2 * b ^ k) (minDigitSeq b k pi e) = 0 ↔
      pairDefect b (2 * b) (minDigitSeq b 1 pi e) = 0 := by
    rw [hsc]
    constructor
    · intro h
      rcases Nat.mul_eq_zero.mp h with h0 | h0
      · omega
      · exact h0
    · intro h; rw [h, Nat.mul_zero]
  rw [hred]
  let seq1 := minDigitSeq b 1 pi e
  -- Helper values of `seq1` at `2*d` and `2*d + 1` for `d < b`
  have hseq_ev : ∀ d, d < b → seq1 (2 * d) = 1 + pi d := by
    intro d hd
    show minDigitSeq b 1 pi e (2 * d) = 1 + pi d
    unfold minDigitSeq
    have hm : 2 * d % 2 = 0 := Nat.mul_mod_right 2 d
    have hdiv : 2 * d / 2 = d := Nat.mul_div_right d (by omega)
    simp only [hm, hdiv, ↓reduceIte, xVal, digitVal, Nat.zero_add, Nat.mul_zero, Nat.mod_eq_of_lt hd]
  have hseq_od : ∀ d, d < b - 1 → seq1 (2 * d + 1) = b + e d := by
    intro d hd
    show minDigitSeq b 1 pi e (2 * d + 1) = b + e d
    unfold minDigitSeq
    have hm : (2 * d + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * d + 1) / 2 = d := by omega
    have hne : d ≠ b - 1 := by omega
    simp only [hm, hdiv, ↓reduceIte, yVal, Nat.mod_eq_of_lt (by omega : d < b), hne,
      digitVal, Nat.mul_zero, Nat.sub_zero, Nat.zero_add, Nat.pow_one]
    have he := hpat.2.2.2.2.1 d hd
    omega
  have hseq_last : seq1 (2 * b - 1) = 2 * b := by
    show minDigitSeq b 1 pi e (2 * b - 1) = 2 * b
    unfold minDigitSeq
    have hm : (2 * b - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * b - 1) / 2 = b - 1 := by omega
    simp only [hm, hdiv, ↓reduceIte, yVal, Nat.mod_eq_of_lt (by omega : b - 1 < b)]
    exact Nat.mul_comm b 2
  constructor
  · -- Forward (`pairDefect b (2 * b) seq1 = 0` ⇒ phase-0 before `dstar`, phase-1 after `dstar`)
    intro hdef0
    have hinv := zero_defect_prefix_inv b (by omega) (2 * b) seq1 hdef0
    -- Key lemma: if `rangeSum seq1 0 i % b = 0`, `seq1 i % b ≠ 0`, and `i + 1 < 2 * b`,
    -- then `(seq1 i + seq1 (i + 1)) % b = 0`!
    have hpair_at : ∀ i, i + 1 < 2 * b → rangeSum seq1 0 i % b = 0 → seq1 i % b ≠ 0 →
        (seq1 i + seq1 (i + 1)) % b = 0 := by
      intro i hi h0 hxi
      have h1_ne : rangeSum seq1 0 (i + 1) % b ≠ 0 := by
        rw [rangeSum_succ_zero]
        exact fun hc => hxi ((mod_add_eq_zero_iff b _ _ (by omega) h0).mp hc)
      have ⟨hko2, hm2⟩ := hinv (i + 2) (by omega)
      have ⟨hko1, hm1⟩ := hinv (i + 1) (by omega)
      have hxi1 : seq1 (i + 1) % b ≠ 0 := by
        intro hc
        have hkstep : keepOut b (i + 2) seq1 = keepOut b (i + 1) seq1 +
            (if rangeSum seq1 0 (i + 1) % b ≠ 0 ∧ seq1 (i + 1) % b = 0 then 1 else 0) := by
          unfold keepOut; simp [sumTo]
        rw [hkstep] at hko2; simp [h1_ne, hc] at hko2
      have hmt2 : movTotal b (i + 2) seq1 = movTotal b (i + 1) seq1 + 1 := by
        unfold movTotal; simp [sumTo, hxi1]
      have hma2 : movArr b (i + 2) seq1 = movArr b (i + 1) seq1 +
          (if rangeSum seq1 0 (i + 1) % b ≠ 0 ∧ rangeSum seq1 0 (i + 2) % b = 0 then 1 else 0) := by
        unfold movArr; simp [sumTo]
      rw [hmt2, hma2] at hm2
      simp [h1_ne] at hm1 hm2
      by_cases h2 : rangeSum seq1 0 (i + 2) % b = 0
      · have hex : rangeSum seq1 0 (i + 2) = rangeSum seq1 0 i + (seq1 i + seq1 (i + 1)) := by
          rw [rangeSum_succ_zero, rangeSum_succ_zero]; omega
        rw [hex] at h2
        exact (mod_add_eq_zero_iff b _ _ (by omega) h0).mp h2
      · simp [h2] at hm2; omega
    -- Induction 1: for all `d ≤ dstar`, `rangeSum seq1 0 (2 * d) % b = 0` and `(∀ u < d, pi u + e u = b - 1)`.
    have hleft : ∀ d, d ≤ dstar →
        rangeSum seq1 0 (2 * d) % b = 0 ∧ (∀ u, u < d → pi u + e u = b - 1) := by
      intro d
      induction d with
      | zero => intro _; exact ⟨by simp [rangeSum], fun _ hu => by omega⟩
      | succ d ih =>
        intro hd_le
        have ⟨hpre0, hprev⟩ := ih (by omega)
        have hne_d : d ≠ dstar := by omega
        have hpi_ne : pi d ≠ b - 1 := fun hc =>
          hne_d (hpat.2.2.1 d dstar (by omega) hdstar (by rw [hc, hpid]))
        have hpi_lt : pi d < b := hpat.2.1 d (by omega)
        have he_d := hpat.2.2.2.2.1 d (by omega)
        have hxi : seq1 (2 * d) % b ≠ 0 := by
          rw [hseq_ev d (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hsum0 := hpair_at (2 * d) (by omega) hpre0 hxi
        rw [hseq_ev d (by omega), hseq_od d (by omega)] at hsum0
        have hpe_mod : (1 + pi d + e d) % b = 0 := by
          have e1 : 1 + pi d + (b + e d) = b + (1 + pi d + e d) := by omega
          rw [e1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod] at hsum0
          exact hsum0
        -- Since `0 ≤ pi d ≤ b - 2` and `1 ≤ e d ≤ b - 1`, `2 ≤ 1 + pi d + e d ≤ 2b - 2`,
        -- so `(1 + pi d + e d) % b = 0` forces `1 + pi d + e d = b`, i.e., `pi d + e d = b - 1`!
        have hpe_eq : pi d + e d = b - 1 := by
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hpe_mod
          have ht1 : t = 1 := by
            by_cases ht0 : t = 0
            · subst ht0; omega
            · by_cases ht2 : 2 ≤ t
              · have : b * 2 ≤ b * t := Nat.mul_le_mul_left b ht2
                omega
              · omega
          subst ht1; omega
        have hnext0 : rangeSum seq1 0 (2 * (d + 1)) % b = 0 := by
          have e2 : 2 * (d + 1) = 2 * d + 2 := by omega
          rw [e2, rangeSum_succ_zero, rangeSum_succ_zero]
          have e3 : rangeSum seq1 0 (2 * d) + seq1 (2 * d) + seq1 (2 * d + 1) =
              rangeSum seq1 0 (2 * d) + (seq1 (2 * d) + seq1 (2 * d + 1)) := by omega
          rw [e3]
          have hs : (seq1 (2 * d) + seq1 (2 * d + 1)) % b = 0 := by
            rw [hseq_ev d (by omega), hseq_od d (by omega)]
            have : 1 + pi d + (b + e d) = 2 * b := by omega
            rw [this]; exact Nat.mul_mod_left 2 b
          exact (mod_add_eq_zero_iff b _ _ (by omega) hpre0).mpr hs
        refine ⟨hnext0, fun u hu => ?_⟩
        by_cases hud : u < d
        · exact hprev u hud
        · have : u = d := by omega
          subst this; exact hpe_eq
    have ⟨hdstar0, hL⟩ := hleft dstar (Nat.le_refl _)
    -- At `2 * dstar`, `seq1 (2 * dstar) = b ≡ 0 mod b`, so `rangeSum seq1 0 (2 * dstar + 1) % b = 0`!
    have hdstar1 : rangeSum seq1 0 (2 * dstar + 1) % b = 0 := by
      rw [rangeSum_succ_zero, hseq_ev dstar hdstar, hpid]
      have : 1 + (b - 1) = b := by omega
      rw [this]
      exact (mod_add_eq_zero_iff b _ _ (by omega) hdstar0).mpr (Nat.mod_self b)
    -- Induction 2: for all `m` with `dstar + m ≤ b - 1`,
    -- `rangeSum seq1 0 (2 * (dstar + m) + 1) % b = 0` and `(∀ u, dstar ≤ u → u < dstar + m → e u + pi (u + 1) = b - 1)`.
    have hright : ∀ m, dstar + m ≤ b - 1 →
        rangeSum seq1 0 (2 * (dstar + m) + 1) % b = 0 ∧
        (∀ u, dstar ≤ u → u < dstar + m → e u + pi (u + 1) = b - 1) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨by simpa using hdstar1, fun _ h1 h2 => by omega⟩
      | succ m ih =>
        intro hm_le
        have ⟨hpre0, hprev⟩ := ih (by omega)
        let d := dstar + m
        have hd_lt : d < b - 1 := by omega
        have hd1_lt : d + 1 < b := by omega
        have he_d := hpat.2.2.2.2.1 d hd_lt
        have hpi1_lt : pi (d + 1) < b := hpat.2.1 (d + 1) hd1_lt
        have hpi1_ne : pi (d + 1) ≠ b - 1 := fun hc => by
          have := hpat.2.2.1 (d + 1) dstar hd1_lt hdstar (by rw [hc, hpid])
          omega
        have hxi : seq1 (2 * d + 1) % b ≠ 0 := by
          rw [hseq_od d hd_lt, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt he_d.2]; omega
        have hsum0 := hpair_at (2 * d + 1) (by omega) hpre0 hxi
        have e_next : 2 * d + 1 + 1 = 2 * (d + 1) := by omega
        rw [e_next, hseq_od d hd_lt, hseq_ev (d + 1) hd1_lt] at hsum0
        have hep_mod : (e d + 1 + pi (d + 1)) % b = 0 := by
          have e1 : b + e d + (1 + pi (d + 1)) = b + (e d + 1 + pi (d + 1)) := by omega
          rw [e1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod] at hsum0
          exact hsum0
        have hep_eq : e d + pi (d + 1) = b - 1 := by
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hep_mod
          have ht1 : t = 1 := by
            by_cases ht0 : t = 0
            · subst ht0; omega
            · by_cases ht2 : 2 ≤ t
              · have : b * 2 ≤ b * t := Nat.mul_le_mul_left b ht2
                omega
              · omega
          subst ht1; omega
        have hnext0 : rangeSum seq1 0 (2 * (dstar + (m + 1)) + 1) % b = 0 := by
          have e2 : 2 * (dstar + (m + 1)) + 1 = (2 * d + 1) + 2 := by omega
          rw [e2, rangeSum_succ_zero, rangeSum_succ_zero]
          have e3 : rangeSum seq1 0 (2 * d + 1) + seq1 (2 * d + 1) + seq1 (2 * d + 1 + 1) =
              rangeSum seq1 0 (2 * d + 1) + (seq1 (2 * d + 1) + seq1 (2 * d + 1 + 1)) := by omega
          rw [e3]
          have hs : (seq1 (2 * d + 1) + seq1 (2 * d + 1 + 1)) % b = 0 := by
            rw [e_next, hseq_od d hd_lt, hseq_ev (d + 1) hd1_lt]
            have : b + e d + (1 + pi (d + 1)) = 2 * b := by omega
            rw [this]; exact Nat.mul_mod_left 2 b
          exact (mod_add_eq_zero_iff b _ _ (by omega) hpre0).mpr hs
        refine ⟨hnext0, fun u hu1 hu2 => ?_⟩
        by_cases hud : u < d
        · exact hprev u hu1 hud
        · have : u = d := by omega
          subst this; exact hep_eq
    have ⟨_, hR⟩ := hright (b - 1 - dstar) (by omega)
    exact ⟨hL, fun d h1 h2 => hR d h1 (by omega)⟩
  · -- Reverse: explicit `AtomQ b` factorization
    -- `pairBlockAtoms b seq1 0 dstar ++ [keep (seq1 (2*dstar))] ++ pairBlockAtoms b seq1 (2*dstar+1) (b - 1 - dstar) ++ [keep (seq1 (2*b - 1))]`!
    rintro ⟨hL, hR⟩
    let atoms :=
      pairBlockAtoms b seq1 0 dstar ++
      [AtomQ.keep (seq1 (2 * dstar))] ++
      pairBlockAtoms b seq1 (2 * dstar + 1) (b - 1 - dstar) ++
      [AtomQ.keep (seq1 (2 * b - 1))]
    have hslice_append : ∀ s a c, sliceList seq1 s (a + c) = sliceList seq1 s a ++ sliceList seq1 (s + a) c := by
      intro s a c
      induction a generalizing s with
      | zero => simp [sliceList]
      | succ a ih =>
        rw [show a + 1 + c = (a + c) + 1 by omega, sliceList_succ_left, sliceList_succ_left,
            ih (s + 1), List.cons_append]
        have : s + 1 + a = s + (a + 1) := by omega
        rw [this]
    have hflat : atomsQFlatten atoms = sliceList seq1 0 (2 * b) := by
      simp only [atoms, atomsQFlatten_append, atomsQFlatten, AtomQ.toList, List.append_nil,
        pairBlockAtoms_flatten]
      have h1 : 2 * b = 2 * dstar + (1 + (2 * (b - 1 - dstar) + 1)) := by omega
      have hrhs : sliceList seq1 0 (2 * b) = sliceList seq1 0 (2 * dstar + (1 + (2 * (b - 1 - dstar) + 1))) :=
        congrArg (sliceList seq1 0) h1
      rw [hrhs, hslice_append 0 (2 * dstar), Nat.zero_add,
          hslice_append (2 * dstar) 1,
          hslice_append (2 * dstar + 1) (2 * (b - 1 - dstar))]
      have hs1 : sliceList seq1 (2 * dstar) 1 = [seq1 (2 * dstar)] := by
        simp [sliceList]
      have hs2 : sliceList seq1 (2 * dstar + 1 + 2 * (b - 1 - dstar)) 1 = [seq1 (2 * b - 1)] := by
        have e : 2 * dstar + 1 + 2 * (b - 1 - dstar) = 2 * b - 1 := by omega
        rw [e]; simp [sliceList]
      rw [hs1, hs2]
      simp [List.append_assoc]
    have hval : ∀ a ∈ atoms, a.valid b := by
      intro a ha
      simp only [atoms, List.mem_append, List.mem_singleton] at ha
      rcases ha with ((hA | rfl) | hB) | rfl
      · refine pairBlockAtoms_valid b (by omega) seq1 dstar 0 (fun j hj => ?_) a hA
        simp only [Nat.zero_add]
        rw [hseq_ev j (by omega), hseq_od j (by omega)]
        have : 1 + pi j + (b + e j) = 2 * b := by have := hL j hj; omega
        rw [this]; exact Nat.mul_mod_left 2 b
      · simp only [AtomQ.valid, hseq_ev dstar hdstar, hpid]
        have : 1 + (b - 1) = b := by omega
        rw [this, Nat.mod_self]
      · refine pairBlockAtoms_valid b (by omega) seq1 (b - 1 - dstar) (2 * dstar + 1) (fun j hj => ?_) a hB
        have e1 : 2 * dstar + 1 + 2 * j = 2 * (dstar + j) + 1 := by omega
        have e2 : 2 * (dstar + j) + 1 + 1 = 2 * (dstar + j + 1) := by omega
        rw [e1, e2, hseq_od (dstar + j) (by omega), hseq_ev (dstar + j + 1) (by omega)]
        have := hR (dstar + j) (by omega) (by omega)
        have : b + e (dstar + j) + (1 + pi (dstar + j + 1)) = 2 * b := by omega
        rw [this]; exact Nat.mul_mod_left 2 b
      · simp only [AtomQ.valid, hseq_last]
        exact Nat.mul_mod_left 2 b
    exact (atomic_decomp_zero_defect b (by omega) (2 * b) seq1 atoms hval hflat).1

/-- **Theorem 3g (`minDigit_full_tower_zero_defect` — Both Boundary Towers `d* = b - 1` and `d* = 0`):**
    If either:
    - Case A (`d* = b - 1`): `pi (b - 1) = b - 1 ∧ ∀ d < b - 1, pi d + e d = b - 1`, OR
    - Case B (`d* = 0`): `pi 0 = b - 1 ∧ ∀ d < b - 1, e d + pi (d + 1) = b - 1`,
    then for EVERY `k ≥ 1`:
    (1) `pairDefect (b ^ k) (2 * b ^ k) (minDigitSeq b k pi e) = 0`;
    (2) `pairDefect d (2 * b ^ k) (minDigitSeq b k pi e) = 0` for EVERY divisor `d ∣ b ^ k` (`2 ≤ d`);
    (3) `8 · S(2 b^k, minDigitSeq b k pi e) ≤ 3 (2 b^k)² + 6 (2 b^k)` (`≤ 3/8 + 3/(4n)`). -/
theorem minDigit_full_tower_zero_defect (b k : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e)
    (htower :
      (pi (b - 1) = b - 1 ∧ ∀ d, d < b - 1 → pi d + e d = b - 1) ∨
      (pi 0 = b - 1 ∧ ∀ d, d < b - 1 → e d + pi (d + 1) = b - 1)) :
    pairDefect (b ^ k) (2 * b ^ k) (minDigitSeq b k pi e) = 0 ∧
    (∀ d, 2 ≤ d → d ∣ b ^ k → pairDefect d (2 * b ^ k) (minDigitSeq b k pi e) = 0) ∧
    8 * distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e) ≤
      3 * (2 * b ^ k) * (2 * b ^ k) + 6 * (2 * b ^ k) := by
  have hb : 2 ≤ b := hpat.1
  have hp := minDigit_isPerm b k pi e hpat
  have hbk2 : 2 ≤ b ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.pow_succ]
    have := pow_pos_of_ge2 b m hb
    have : 1 * b ≤ b ^ m * b := Nat.mul_le_mul_right b this
    omega
  -- Helper: `yVal b k pi e (b^k - 1) = 2 * b^k` for ALL `(pi, e)`!
  have hy_last : ∀ m, yVal b m pi e (b ^ m - 1) = 2 * b ^ m := by
    intro m
    induction m with
    | zero => simp [yVal]
    | succ m ih =>
      have hpm := pow_pos_of_ge2 b m hb
      have hpow : b ^ (m + 1) = b * b ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv_eq : b ^ (m + 1) - 1 = b * (b ^ m - 1) + (b - 1) := by
        have : b * (b ^ m - 1) + b = b * b ^ m := by
          have : (b ^ m - 1) + 1 = b ^ m := by omega
          calc b * (b ^ m - 1) + b = b * ((b ^ m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = b * b ^ m := by rw [this]
        omega
      have hd : (b ^ (m + 1) - 1) / b = b ^ m - 1 := by
        rw [hdiv_eq, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt (by omega : b - 1 < b), Nat.add_zero]
      have hm : (b ^ (m + 1) - 1) % b = b - 1 := by
        rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b - 1 < b)]
      simp only [yVal, hm, hd, ↓reduceIte, ih]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
  apply pair_sum_n_zero_defect (b ^ k) hbk2 (minDigitSeq b k pi e) hp
  rcases htower with ⟨hpi_last, hpe⟩ | ⟨hpi_zero, hep⟩
  · -- Case A: `xVal + yVal = 2 * b^k` for `j < b^k - 1`, and `xVal (b^k - 1) = b^k`!
    left
    have hA_last : ∀ m, digitVal b m pi (b ^ m - 1) = b ^ m - 1 := by
      intro m
      induction m with
      | zero => simp [digitVal]
      | succ m ih =>
        have hpm := pow_pos_of_ge2 b m hb
        have hpow : b ^ (m + 1) = b * b ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        have hdiv_eq : b ^ (m + 1) - 1 = b * (b ^ m - 1) + (b - 1) := by
          have : b * (b ^ m - 1) + b = b * b ^ m := by
            have : (b ^ m - 1) + 1 = b ^ m := by omega
            calc b * (b ^ m - 1) + b = b * ((b ^ m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = b * b ^ m := by rw [this]
          omega
        have hd : (b ^ (m + 1) - 1) / b = b ^ m - 1 := by
          rw [hdiv_eq, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt (by omega : b - 1 < b), Nat.add_zero]
        have hm : (b ^ (m + 1) - 1) % b = b - 1 := by
          rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b - 1 < b)]
        simp only [digitVal, hd, hm, ih, hpi_last]
        omega
    have hA_pair : ∀ m j, j < b ^ m - 1 → xVal b m pi j + yVal b m pi e j = 2 * b ^ m := by
      intro m
      induction m with
      | zero => intro j hj; simp at hj
      | succ m ih =>
        intro j hj
        have hpow : b ^ (m + 1) = b * b ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        have hq_lt : j / b < b ^ m := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
          rw [Nat.pow_succ] at hj; omega)
        have hr_lt : j % b < b := Nat.mod_lt j (by omega)
        by_cases hlast : j % b = b - 1
        · have hq_strict : j / b < b ^ m - 1 := by
            by_cases hok : j / b < b ^ m - 1
            · exact hok
            · exfalso
              have hqeq : j / b = b ^ m - 1 := by omega
              have hpm := pow_pos_of_ge2 b m hb
              have hdiv := Nat.div_add_mod j b
              have : b * (b ^ m - 1) + b = b * b ^ m := by
                have : (b ^ m - 1) + 1 = b ^ m := by omega
                calc b * (b ^ m - 1) + b = b * ((b ^ m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
                  _ = b * b ^ m := by rw [this]
              rw [hqeq] at hdiv; omega
          simp only [xVal, digitVal, yVal, hlast, ↓reduceIte, hpi_last]
          have hih := ih (j / b) hq_strict
          simp only [xVal] at hih
          have e1 : 1 + (b * digitVal b m pi (j / b) + (b - 1)) + b * yVal b m pi e (j / b) =
              b * (1 + digitVal b m pi (j / b) + yVal b m pi e (j / b)) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
          rw [e1, hih, hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
        · have hdv := digitVal_lt b pi e hpat m (j / b) hq_lt
          have hej := hpat.2.2.2.2.1 (j % b) (by omega)
          have hpej := hpe (j % b) (by omega)
          simp only [xVal, digitVal, yVal, hlast, ↓reduceIte]
          have hle : b * (digitVal b m pi (j / b) + 1) ≤ b * b ^ m := Nat.mul_le_mul_left b hdv
          have hexp : b * digitVal b m pi (j / b) + b = b * (digitVal b m pi (j / b) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      unfold minDigitSeq
      have hm0 : 2 * j % 2 = 0 := Nat.mul_mod_right 2 j
      have hd0 : 2 * j / 2 = j := Nat.mul_div_right j (by omega)
      have hm1 : (2 * j + 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * j + 1) / 2 = j := by omega
      simp only [hm0, hd0, hm1, hd1, ↓reduceIte]
      exact hA_pair k j hj
    · unfold minDigitSeq
      have hm0 : (2 * b ^ k - 2) % 2 = 0 := by omega
      have hd0 : (2 * b ^ k - 2) / 2 = b ^ k - 1 := by omega
      simp only [hm0, hd0, ↓reduceIte, xVal, hA_last k]
      omega
    · unfold minDigitSeq
      have hm1 : (2 * b ^ k - 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * b ^ k - 1) / 2 = b ^ k - 1 := by omega
      simp only [hm1, hd1, ↓reduceIte, hy_last k]
  · right
    have hB_zero : ∀ m, digitVal b m pi 0 = b ^ m - 1 := by
      intro m
      induction m with
      | zero => simp [digitVal]
      | succ m ih =>
        have hpm := pow_pos_of_ge2 b m hb
        have hpow : b ^ (m + 1) = b * b ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        simp only [digitVal, Nat.zero_div, Nat.zero_mod, ih, hpi_zero]
        have : b * (b ^ m - 1) + b = b * b ^ m := by
          have : (b ^ m - 1) + 1 = b ^ m := by omega
          calc b * (b ^ m - 1) + b = b * ((b ^ m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = b * b ^ m := by rw [this]
        omega
    have hB_pair : ∀ m j, j < b ^ m - 1 → yVal b m pi e j + xVal b m pi (j + 1) = 2 * b ^ m := by
      intro m
      induction m with
      | zero => intro j hj; simp at hj
      | succ m ih =>
        intro j hj
        have hpow : b ^ (m + 1) = b * b ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        have hq_lt : j / b < b ^ m := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by
          rw [Nat.pow_succ] at hj; omega)
        have hr_lt : j % b < b := Nat.mod_lt j (by omega)
        have hdiv := Nat.div_add_mod j b
        by_cases hlast : j % b = b - 1
        · have hq_strict : j / b < b ^ m - 1 := by
            by_cases hok : j / b < b ^ m - 1
            · exact hok
            · exfalso
              have hqeq : j / b = b ^ m - 1 := by omega
              have hpm := pow_pos_of_ge2 b m hb
              have : b * (b ^ m - 1) + b = b * b ^ m := by
                have : (b ^ m - 1) + 1 = b ^ m := by omega
                calc b * (b ^ m - 1) + b = b * ((b ^ m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
                  _ = b * b ^ m := by rw [this]
              rw [hqeq] at hdiv; omega
          have hj1_eq : j + 1 = b * (j / b + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          have hd1 : (j + 1) / b = j / b + 1 := by
            rw [hj1_eq, Nat.mul_div_right _ (by omega)]
          have hm1 : (j + 1) % b = 0 := by
            rw [hj1_eq, Nat.mul_mod_right]
          simp only [yVal, xVal, digitVal, hlast, hd1, hm1, ↓reduceIte, hpi_zero]
          have hih := ih (j / b) hq_strict
          simp only [xVal] at hih
          have e1 : b * yVal b m pi e (j / b) + (1 + (b * digitVal b m pi (j / b + 1) + (b - 1))) =
              b * (yVal b m pi e (j / b) + (1 + digitVal b m pi (j / b + 1))) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
          rw [e1, hih, hpow, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
        · have hj1_eq : j + 1 = b * (j / b) + (j % b + 1) := by omega
          have hd1 : (j + 1) / b = j / b := by
            rw [hj1_eq, Nat.mul_add_div (by omega : 0 < b),
                Nat.div_eq_of_lt (by omega : j % b + 1 < b), Nat.add_zero]
          have hm1 : (j + 1) % b = j % b + 1 := by
            rw [hj1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : j % b + 1 < b)]
          have hdv := digitVal_lt b pi e hpat m (j / b) hq_lt
          have hej := hpat.2.2.2.2.1 (j % b) (by omega)
          have hepj := hep (j % b) (by omega)
          simp only [yVal, xVal, digitVal, hlast, hd1, hm1, ↓reduceIte]
          have hle : b * (digitVal b m pi (j / b) + 1) ≤ b * b ^ m := Nat.mul_le_mul_left b hdv
          have hexp : b * digitVal b m pi (j / b) + b = b * (digitVal b m pi (j / b) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
    refine ⟨?_, ?_, ?_⟩
    · unfold minDigitSeq
      simp only [Nat.zero_mod, Nat.zero_div, ↓reduceIte, xVal, hB_zero k]
      omega
    · intro j hj
      unfold minDigitSeq
      have hm1 : (2 * j + 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * j + 1) / 2 = j := by omega
      have hm2 : (2 * j + 2) % 2 = 0 := by omega
      have hd2 : (2 * j + 2) / 2 = j + 1 := by omega
      simp only [hm1, hd1, hm2, hd2, ↓reduceIte]
      exact hB_pair k j hj
    · unfold minDigitSeq
      have hm1 : (2 * b ^ k - 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * b ^ k - 1) / 2 = b ^ k - 1 := by omega
      simp only [hm1, hd1, ↓reduceIte, hy_last k]

/-! ## 4. Machine-Checked `METH-43` & `BND-25` Sub-Quadratic Upper Bound + Unified Corollaries -/

/-- `k`-independent `(Δdigit, Δsmall)` pair for `F - F`, `G - G`, and `G - F`. -/
def ffPair (pi e : Nat → Nat) (d0 d1 : Nat) : Int × Int :=
  ((d1 : Int) - (d0 : Int), (prefPE pi e d1 : Int) - (prefPE pi e d0 : Int))

def ggPair (pi e : Nat → Nat) (d0 d1 : Nat) : Int × Int :=
  ((d1 : Int) - (d0 : Int),
   ((prefPE pi e d1 + pi d1 : Nat) : Int) - ((prefPE pi e d0 + pi d0 : Nat) : Int))

def gfPair (pi e : Nat → Nat) (d0 d1 : Nat) : Int × Int :=
  ((d1 : Int) - (d0 : Int),
   ((prefPE pi e d1 + pi d1 : Nat) : Int) - (prefPE pi e d0 : Int))

def negPair (p : Int × Int) : Int × Int := (-p.1, -p.2)

/-- Evaluate a single `(Δdigit, Δsmall)` pair with `K = 2 b^k - b + 1`. -/
def evalPair (K : Int) (p : Int × Int) : Int := p.1 * K + p.2

/-- Evaluate a `k`-tuple of pairs in base `b` (head = lowest digit, matching `digitSum` recursion). -/
def evalTuple (b : Nat) (K : Int) : List (Int × Int) → Int
  | [] => 0
  | p :: ps => (b : Int) * evalTuple b K ps + evalPair K p

/-- Cartesian `k`-th power of a list `L : List α`. -/
def listPow {α : Type} (L : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => L.flatMap fun p => (listPow L k).map fun ps => p :: ps

theorem listPow_length {α : Type} (L : List α) :
    ∀ k, (listPow L k).length = L.length ^ k
  | 0 => by simp [listPow]
  | k + 1 => by
    simp only [listPow, List.length_flatMap]
    have hconst : (L.map (fun x => ((listPow L k).map (fun ps => x :: ps)).length)).sum =
        L.length * (listPow L k).length := by
      have hm : ∀ (l : List α) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
        intro l c
        induction l with
        | nil => simp
        | cons _ tl ih => simp [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have heq : (L.map (fun x => ((listPow L k).map (fun ps => x :: ps)).length)) =
          L.map (fun _ => (listPow L k).length) := by
        apply List.map_congr_left; intro _ _; simp
      rw [heq, hm]
    rw [hconst, listPow_length L k, Nat.pow_succ, Nat.mul_comm]

theorem mem_listPow {α : Type} {L : List α} :
    ∀ {k} {xs : List α}, xs ∈ listPow L k ↔ xs.length = k ∧ ∀ x ∈ xs, x ∈ L
  | 0, xs => by
    cases xs with
    | nil => simp [listPow]
    | cons _ _ => simp [listPow]
  | k + 1, xs => by
    cases xs with
    | nil => simp [listPow]
    | cons a as =>
      simp only [listPow, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨p, hp, ps, hps, rfl, rfl⟩
        have ⟨hlen, hall⟩ := (mem_listPow (L := L)).mp hps
        refine ⟨by omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hp
        · exact hall x hx'
      · rintro ⟨hlen, hall⟩
        refine ⟨a, hall a List.mem_cons_self, as, ?_, rfl, rfl⟩
        exact (mem_listPow (L := L)).mpr ⟨by omega, fun x hx => hall x (List.mem_cons_of_mem a hx)⟩

/-- Extract the length-`k` tuple of pairs `(f (a_i) (c_i))` matching `digitSum` recursion. -/
def digitPairs (b : Nat) (f : Nat → Nat → Int × Int) : Nat → Nat → Nat → List (Int × Int)
  | 0, _, _ => []
  | k + 1, a, c => f (a % b) (c % b) :: digitPairs b f k (a / b) (c / b)

theorem digitPairs_mem {b : Nat} (hb : 2 ≤ b) {f : Nat → Nat → Int × Int} {L : List (Int × Int)}
    (hcov : ∀ d0 d1, d0 < b → d1 < b → f d0 d1 ∈ L) :
    ∀ k a c, digitPairs b f k a c ∈ listPow L k
  | 0, _, _ => by simp [digitPairs, listPow]
  | k + 1, a, c => by
    apply (mem_listPow (L := L)).mpr
    have ih := (mem_listPow (L := L)).mp (digitPairs_mem hb hcov k (a / b) (c / b))
    refine ⟨by simp [digitPairs, ih.1], fun x hx => ?_⟩
    simp only [digitPairs, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hcov (a % b) (c % b) (Nat.mod_lt a (by omega)) (Nat.mod_lt c (by omega))
    · exact ih.2 x hx'

theorem evalTuple_digitPairs (b : Nat) (W0 W1 : Nat → Nat) (f : Nat → Nat → Int × Int) (K : Int)
    (heval : ∀ d0 d1, d0 < b → d1 < b → evalPair K (f d0 d1) = (W1 d1 : Int) - (W0 d0 : Int))
    (hb : 2 ≤ b) :
    ∀ k a c, evalTuple b K (digitPairs b f k a c) =
      (digitSum b W1 k c : Int) - (digitSum b W0 k a : Int)
  | 0, _, _ => by simp [digitPairs, evalTuple, digitSum]
  | k + 1, a, c => by
    simp only [digitPairs, evalTuple, digitSum]
    rw [evalTuple_digitPairs b W0 W1 f K heval hb k (a / b) (c / b),
        heval (a % b) (c % b) (Nat.mod_lt a (by omega)) (Nat.mod_lt c (by omega))]
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [Int.mul_sub]
    omega

theorem evalTuple_neg (b : Nat) (K : Int) :
    ∀ xs, evalTuple b K (xs.map negPair) = -evalTuple b K xs
  | [] => by simp [evalTuple]
  | p :: ps => by
    simp only [List.map_cons, evalTuple, evalTuple_neg b K ps, evalPair, negPair]
    have hmul : (-p.1) * K = -(p.1 * K) := Int.neg_mul p.1 K
    have hmul2 : (b : Int) * -evalTuple b K ps = -((b : Int) * evalTuple b K ps) :=
      Int.mul_neg (b : Int) (evalTuple b K ps)
    rw [hmul, hmul2]
    omega

/-- Symmetry bound: if `L` is `Nodup`, negation-closed, and contains `(0, 0)`, then in `listPow L k`
    the positive-evaluating tuples satisfy `2 * pos.length + 1 ≤ L.length ^ k`. -/
theorem listPow_pos_bound (b k : Nat) (K : Int) (L : List (Int × Int))
    (hnd : L.Nodup)
    (hzero : (0, 0) ∈ L)
    (hneg : ∀ p ∈ L, negPair p ∈ L) :
    2 * ((listPow L k).filter (fun xs => decide (0 < evalTuple b K xs))).length + 1 ≤
      L.length ^ k := by
  have hnd_pow : ∀ m, (listPow L m).Nodup := by
    intro m
    induction m with
    | zero => simp [listPow]
    | succ m ih =>
      have hfm : ∀ (l : List (Int × Int)), l.Nodup →
          (l.flatMap fun p => (listPow L m).map (fun ps => p :: ps)).Nodup := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ihx =>
          have ⟨hnx, hndxs⟩ := List.nodup_cons.mp hl
          simp only [List.flatMap_cons]
          rw [List.nodup_append]
          refine ⟨?_, ihx hndxs, ?_⟩
          · have hmap : ∀ (ll : List (List (Int × Int))), ll.Nodup →
                (ll.map (fun ps => x :: ps)).Nodup := by
              intro ll hll
              induction ll with
              | nil => simp
              | cons y ys ihy =>
                have ⟨hny, hndys⟩ := List.nodup_cons.mp hll
                simp only [List.map_cons]
                refine List.nodup_cons.mpr ⟨?_, ihy hndys⟩
                intro hm
                rw [List.mem_map] at hm
                obtain ⟨z, hz, heq⟩ := hm
                have : z = y := by injection heq
                exact hny (this ▸ hz)
            exact hmap _ ih
          · intro u hu v hv heq
            subst heq
            rw [List.mem_map] at hu
            rw [List.mem_flatMap] at hv
            obtain ⟨ps1, _, rfl⟩ := hu
            obtain ⟨y, hy, hv'⟩ := hv
            rw [List.mem_map] at hv'
            obtain ⟨ps2, _, heq'⟩ := hv'
            have : y = x := by injection heq'
            exact hnx (this ▸ hy)
      exact hfm L hnd
  let all := listPow L k
  let pos := all.filter (fun xs => decide (0 < evalTuple b K xs))
  let neg := all.filter (fun xs => decide (evalTuple b K xs < 0))
  let zeroList : List (Int × Int) := List.replicate k (0, 0)
  have hz_mem : zeroList ∈ all := by
    apply (mem_listPow (L := L)).mpr
    refine ⟨List.length_replicate, fun x hx => ?_⟩
    rw [List.eq_of_mem_replicate hx]; exact hzero
  have hz_eval : evalTuple b K zeroList = 0 := by
    have hrep : ∀ m, evalTuple b K (List.replicate m (0, 0)) = 0 := by
      intro m; induction m with
      | zero => simp [evalTuple]
      | succ m ih => simp [List.replicate_succ, evalTuple, evalPair, ih]
    exact hrep k
  have hpos_le_neg : pos.length ≤ neg.length := by
    have hnd_pos : pos.Nodup := List.Nodup.sublist List.filter_sublist (hnd_pow k)
    have hmap_nd : (pos.map (List.map negPair)).Nodup := by
      have hneg_inv : ∀ xs : List (Int × Int), (xs.map negPair).map negPair = xs := by
        intro xs; induction xs with
        | nil => simp
        | cons p ps ih => simp [negPair, ih]
      have hgen : ∀ (ll : List (List (Int × Int))), ll.Nodup →
          (ll.map (List.map negPair)).Nodup := by
        intro ll hll; induction ll with
        | nil => simp
        | cons y ys ih =>
          have ⟨hny, hndys⟩ := List.nodup_cons.mp hll
          simp only [List.map_cons]
          refine List.nodup_cons.mpr ⟨?_, ih hndys⟩
          intro hm; rw [List.mem_map] at hm
          obtain ⟨z, hz, heq⟩ := hm
          have : z = y := by
            have h2 := congrArg (List.map negPair) heq
            rw [hneg_inv, hneg_inv] at h2; exact h2
          exact hny (this ▸ hz)
      exact hgen pos hnd_pos
    have hsub : ∀ ys ∈ pos.map (List.map negPair), ys ∈ neg := by
      intro ys hys
      rw [List.mem_map] at hys
      obtain ⟨xs, hxs, rfl⟩ := hys
      rw [List.mem_filter] at hxs ⊢
      have ⟨hlen, hall⟩ := (mem_listPow (L := L)).mp hxs.1
      refine ⟨(mem_listPow (L := L)).mpr ⟨by simp [hlen], fun x hx => ?_⟩, ?_⟩
      · rw [List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        exact hneg p (hall p hp)
      · have hpos_ev : 0 < evalTuple b K xs := of_decide_eq_true hxs.2
        rw [evalTuple_neg]
        exact decide_eq_true (by omega)
    have hle := length_le_of_nodup_subset hmap_nd hsub
    simp only [List.length_map] at hle
    exact hle
  have hnd_union : (zeroList :: (pos ++ neg)).Nodup := by
    have hnd_pos : pos.Nodup := List.Nodup.sublist List.filter_sublist (hnd_pow k)
    have hnd_neg : neg.Nodup := List.Nodup.sublist List.filter_sublist (hnd_pow k)
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_pos, hnd_neg, ?_⟩⟩
    · intro hm
      rw [List.mem_append] at hm
      rcases hm with hp | hn
      · rw [List.mem_filter] at hp
        have : 0 < evalTuple b K zeroList := of_decide_eq_true hp.2
        omega
      · rw [List.mem_filter] at hn
        have : evalTuple b K zeroList < 0 := of_decide_eq_true hn.2
        omega
    · intro a ha c hc heq
      subst heq
      rw [List.mem_filter] at ha hc
      have h1 : 0 < evalTuple b K a := of_decide_eq_true ha.2
      have h2 : evalTuple b K a < 0 := of_decide_eq_true hc.2
      omega
  have hsub_all : ∀ xs ∈ zeroList :: (pos ++ neg), xs ∈ all := by
    intro xs hxs
    rcases List.mem_cons.mp hxs with rfl | hrest
    · exact hz_mem
    · rw [List.mem_append] at hrest
      rcases hrest with hp | hn
      · exact (List.mem_filter.mp hp).1
      · exact (List.mem_filter.mp hn).1
  have hle := length_le_of_nodup_subset hnd_union hsub_all
  simp only [List.length_cons, List.length_append, all, listPow_length] at hle
  change 2 * pos.length + 1 ≤ L.length ^ k
  omega

/-- **Theorem 4a (`minDigit_subquadratic_bound` — First Machine-Checked Core Lean 4 Proof of `METH-43`):**
    For EVERY `b ≥ 2, k ≥ 1`, valid `(π, e)`, and `k`-independent `Int × Int` tables
    `L_FF, L_GG, L_GF` covering all `ffPair`, `ggPair`, `gfPair` (`L_FF, L_GG` `Nodup`, containing
    `(0, 0)`, and negation-closed):
      `distinctSumCount (2 * b^k) (minDigitSeq b k pi e) ≤
        (L_FF.length ^ k - 1) / 2 + (L_GG.length ^ k - 1) / 2 + L_GF.length ^ k + 2 * b ^ k`. -/
theorem minDigit_subquadratic_bound (b k : Nat) (_hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e)
    (L_FF L_GG L_GF : List (Int × Int))
    (hFF_nd : L_FF.Nodup) (hFF_0 : (0, 0) ∈ L_FF) (hFF_neg : ∀ p ∈ L_FF, negPair p ∈ L_FF)
    (hFF_cov : ∀ d0 d1, d0 < b → d1 < b → ffPair pi e d0 d1 ∈ L_FF)
    (hGG_nd : L_GG.Nodup) (hGG_0 : (0, 0) ∈ L_GG) (hGG_neg : ∀ p ∈ L_GG, negPair p ∈ L_GG)
    (hGG_cov : ∀ d0 d1, d0 < b → d1 < b → ggPair pi e d0 d1 ∈ L_GG)
    (hGF_cov : ∀ d0 d1, d0 < b → d1 < b → gfPair pi e d0 d1 ∈ L_GF) :
    distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e) ≤
      (L_FF.length ^ k - 1) / 2 + (L_GG.length ^ k - 1) / 2 + L_GF.length ^ k + 2 * b ^ k := by
  have hb : 2 ≤ b := hpat.1
  let seq := minDigitSeq b k pi e
  let n := 2 * b ^ k
  let K : Int := ((2 * b ^ k - b + 1 : Nat) : Int)
  let covFF : List Nat :=
    ((listPow L_FF k).filter (fun xs => decide (0 < evalTuple b K xs))).map
      (fun xs => (evalTuple b K xs).natAbs)
  let covGG : List Nat :=
    ((listPow L_GG k).filter (fun xs => decide (0 < evalTuple b K xs))).map
      (fun xs => (evalTuple b K xs).natAbs)
  let covGF : List Nat :=
    (listPow L_GF k).map (fun xs => (1 + evalTuple b K xs).natAbs)
  let covT : List Nat :=
    (List.range n).map (fun u => rangeSum seq 0 n - rangeSum seq 0 u)
  let cover : List Nat := covFF ++ covGG ++ covGF ++ covT
  have hev_FF : ∀ d0 d1, d0 < b → d1 < b →
      evalPair K (ffPair pi e d0 d1) = (wF b k pi e d1 : Int) - (wF b k pi e d0 : Int) := by
    intro d0 d1 _ _
    simp only [evalPair, ffPair, wF, K, Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul]
    omega
  have hev_GG : ∀ d0 d1, d0 < b → d1 < b →
      evalPair K (ggPair pi e d0 d1) = (wG b k pi e d1 : Int) - (wG b k pi e d0 : Int) := by
    intro d0 d1 _ _
    simp only [evalPair, ggPair, wG, wF, K, Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul]
    omega
  have hev_GF : ∀ d0 d1, d0 < b → d1 < b →
      evalPair K (gfPair pi e d0 d1) = (wG b k pi e d1 : Int) - (wF b k pi e d0 : Int) := by
    intro d0 d1 _ _
    simp only [evalPair, gfPair, wG, wF, K, Int.natCast_add, Int.natCast_mul]
    rw [Int.sub_mul]
    omega
  have hsub : ∀ s ∈ (allConsecSums n seq).eraseDups, s ∈ cover := by
    intro s hs
    have hm := List.mem_eraseDups.mp hs
    obtain ⟨u, d, hu, hd, rfl⟩ := mem_all n seq s hm
    have hperm := minDigit_isPerm b k pi e hpat
    have hs_pos : 1 ≤ segSum seq u (u + d) := seg_pos seq u d (hperm.1 _ (by omega)).1
    have hseg := seg_eq seq u d
    let v := u + (d + 1)
    have hv_def : v = u + (d + 1) := rfl
    have hv_le : v ≤ n := by omega
    have hseg_v : rangeSum seq 0 v = rangeSum seq 0 u + segSum seq u (u + d) := by
      rw [hv_def]; exact hseg
    have hdiff : (segSum seq u (u + d) : Int) = (rangeSum seq 0 v : Int) - (rangeSum seq 0 u : Int) := by
      omega
    by_cases hv_end : v = n
    · have hmemT : segSum seq u (u + d) ∈ covT := by
        simp only [covT, List.mem_map, List.mem_range]
        refine ⟨u, hu, ?_⟩
        rw [hv_end] at hseg_v; omega
      simp only [cover, List.mem_append]
      exact Or.inr hmemT
    · have hv_lt : v < n := by omega
      let a := u / 2
      let c := v / 2
      have ha : a < b ^ k := by omega
      have hc : c < b ^ k := by omega
      by_cases eu : u % 2 = 0 <;> by_cases ev : v % 2 = 0
      · have hu_eq : u = 2 * a := by omega
        have hv_eq : v = 2 * c := by omega
        have hF_u := minDigit_prefix_F b pi e hpat k a ha
        have hF_v := minDigit_prefix_F b pi e hpat k c hc
        rw [← hu_eq] at hF_u; rw [← hv_eq] at hF_v
        let xs := digitPairs b (ffPair pi e) k a c
        have hxs_mem := digitPairs_mem hb hFF_cov k a c
        have hxs_ev : evalTuple b K xs = (segSum seq u (u + d) : Int) := by
          rw [evalTuple_digitPairs b (wF b k pi e) (wF b k pi e) (ffPair pi e) K hev_FF hb k a c,
              ← hF_u, ← hF_v]
          exact hdiff.symm
        have hmemFF : segSum seq u (u + d) ∈ covFF := by
          simp only [covFF, List.mem_map, List.mem_filter]
          refine ⟨xs, ⟨hxs_mem, decide_eq_true (by omega)⟩, ?_⟩
          rw [hxs_ev]; simp
        simp only [cover, List.mem_append]
        exact Or.inl (Or.inl (Or.inl hmemFF))
      · have hu_eq : u = 2 * a := by omega
        have hv_eq : v = 2 * c + 1 := by omega
        have hF_u := minDigit_prefix_F b pi e hpat k a ha
        have hG_v := minDigit_prefix_G b k pi e hpat c hc
        rw [← hu_eq] at hF_u; rw [← hv_eq] at hG_v
        let xs := digitPairs b (gfPair pi e) k a c
        have hxs_mem := digitPairs_mem hb hGF_cov k a c
        have hxs_ev : 1 + evalTuple b K xs = (segSum seq u (u + d) : Int) := by
          rw [evalTuple_digitPairs b (wF b k pi e) (wG b k pi e) (gfPair pi e) K hev_GF hb k a c]
          have hF_int : (rangeSum seq 0 u : Int) = (digitSum b (wF b k pi e) k a : Int) :=
            congrArg (fun x : Nat => (x : Int)) hF_u
          have hG_int : (rangeSum seq 0 v : Int) = 1 + (digitSum b (wG b k pi e) k c : Int) := by
            have := congrArg (fun x : Nat => (x : Int)) hG_v
            simpa [Int.natCast_add] using this
          omega
        have hmemGF : segSum seq u (u + d) ∈ covGF := by
          simp only [covGF, List.mem_map]
          refine ⟨xs, hxs_mem, ?_⟩
          rw [hxs_ev]; simp
        simp only [cover, List.mem_append]
        exact Or.inl (Or.inr hmemGF)
      · have hu_eq : u = 2 * a + 1 := by omega
        have hv_eq : v = 2 * c := by omega
        have hG_u := minDigit_prefix_G b k pi e hpat a ha
        have hF_v := minDigit_prefix_F b pi e hpat k c hc
        rw [← hu_eq] at hG_u; rw [← hv_eq] at hF_v
        let xs := digitPairs b (gfPair pi e) k c a
        have hxs_mem := digitPairs_mem hb hGF_cov k c a
        have hxs_ev : 1 + evalTuple b K xs = -((segSum seq u (u + d) : Int)) := by
          rw [evalTuple_digitPairs b (wF b k pi e) (wG b k pi e) (gfPair pi e) K hev_GF hb k c a]
          have hF_int : (rangeSum seq 0 v : Int) = (digitSum b (wF b k pi e) k c : Int) :=
            congrArg (fun x : Nat => (x : Int)) hF_v
          have hG_int : (rangeSum seq 0 u : Int) = 1 + (digitSum b (wG b k pi e) k a : Int) := by
            have := congrArg (fun x : Nat => (x : Int)) hG_u
            simpa [Int.natCast_add] using this
          omega
        have hmemGF : segSum seq u (u + d) ∈ covGF := by
          simp only [covGF, List.mem_map]
          refine ⟨xs, hxs_mem, ?_⟩
          rw [hxs_ev]; simp
        simp only [cover, List.mem_append]
        exact Or.inl (Or.inr hmemGF)
      · have hu_eq : u = 2 * a + 1 := by omega
        have hv_eq : v = 2 * c + 1 := by omega
        have hG_u := minDigit_prefix_G b k pi e hpat a ha
        have hG_v := minDigit_prefix_G b k pi e hpat c hc
        rw [← hu_eq] at hG_u; rw [← hv_eq] at hG_v
        let xs := digitPairs b (ggPair pi e) k a c
        have hxs_mem := digitPairs_mem hb hGG_cov k a c
        have hxs_ev : evalTuple b K xs = (segSum seq u (u + d) : Int) := by
          rw [evalTuple_digitPairs b (wG b k pi e) (wG b k pi e) (ggPair pi e) K hev_GG hb k a c]
          have hGu_int : (rangeSum seq 0 u : Int) = 1 + (digitSum b (wG b k pi e) k a : Int) := by
            have := congrArg (fun x : Nat => (x : Int)) hG_u
            simpa [Int.natCast_add] using this
          have hGv_int : (rangeSum seq 0 v : Int) = 1 + (digitSum b (wG b k pi e) k c : Int) := by
            have := congrArg (fun x : Nat => (x : Int)) hG_v
            simpa [Int.natCast_add] using this
          omega
        have hmemGG : segSum seq u (u + d) ∈ covGG := by
          simp only [covGG, List.mem_map, List.mem_filter]
          refine ⟨xs, ⟨hxs_mem, decide_eq_true (by omega)⟩, ?_⟩
          rw [hxs_ev]; simp
        simp only [cover, List.mem_append]
        exact Or.inl (Or.inl (Or.inr hmemGG))
  have hle := length_le_of_nodup_subset (nodup_eraseDups (allConsecSums n seq)) hsub
  have hFF_len := listPow_pos_bound b k K L_FF hFF_nd hFF_0 hFF_neg
  have hGG_len := listPow_pos_bound b k K L_GG hGG_nd hGG_0 hGG_neg
  have hlen_cov : cover.length = covFF.length + covGG.length + covGF.length + covT.length := by
    simp [cover, List.length_append]; omega
  have hcovFF : covFF.length ≤ (L_FF.length ^ k - 1) / 2 := by
    simp only [covFF, List.length_map]; omega
  have hcovGG : covGG.length ≤ (L_GG.length ^ k - 1) / 2 := by
    simp only [covGG, List.length_map]; omega
  have hcovGF : covGF.length = L_GF.length ^ k := by
    simp [covGF, listPow_length]
  have hcovT : covT.length = 2 * b ^ k := by
    simp [covT, n]
  unfold distinctSumCount
  change (allConsecSums n seq).eraseDups.length ≤ _
  omega

/-! ### 4.1 Automated Finite-Table Reflection Helper (Zero `native_decide`, Pure Kernel `decide`) -/

/-- Compute deduplicated image list of `f : Nat → Nat → Int × Int` on `[0, b) × [0, b)`. -/
def tablePairs (b : Nat) (f : Nat → Nat → Int × Int) : List (Int × Int) :=
  ((List.range b).flatMap fun d0 => (List.range b).map fun d1 => f d0 d1).eraseDups

theorem nodup_eraseDups_gen {α : Type} [BEq α] [LawfulBEq α] : (l : List α) → l.eraseDups.Nodup
  | [] => by simp [List.eraseDups_nil]
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := nodup_eraseDups_gen (as.filter fun b => !b == a)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    simp at hmem
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals have := List.length_filter_le (fun b => !b == a) as
  all_goals omega

theorem mem_tablePairs (b : Nat) (f : Nat → Nat → Int × Int) (d0 d1 : Nat) (h0 : d0 < b) (h1 : d1 < b) :
    f d0 d1 ∈ tablePairs b f := by
  unfold tablePairs
  rw [List.mem_eraseDups, List.mem_flatMap]
  refine ⟨d0, List.mem_range.mpr h0, ?_⟩
  rw [List.mem_map]
  exact ⟨d1, List.mem_range.mpr h1, rfl⟩

theorem zero_mem_tablePairs_ff (b : Nat) (hb : 2 ≤ b) (pi e : Nat → Nat) :
    (0, 0) ∈ tablePairs b (ffPair pi e) := by
  have h := mem_tablePairs b (ffPair pi e) 0 0 (by omega) (by omega)
  simpa [ffPair] using h

theorem zero_mem_tablePairs_gg (b : Nat) (hb : 2 ≤ b) (pi e : Nat → Nat) :
    (0, 0) ∈ tablePairs b (ggPair pi e) := by
  have h := mem_tablePairs b (ggPair pi e) 0 0 (by omega) (by omega)
  simpa [ggPair] using h

theorem neg_mem_tablePairs_ff (b : Nat) (pi e : Nat → Nat) :
    ∀ p ∈ tablePairs b (ffPair pi e), negPair p ∈ tablePairs b (ffPair pi e) := by
  intro p hp
  unfold tablePairs at hp ⊢
  rw [List.mem_eraseDups, List.mem_flatMap] at hp
  obtain ⟨d0, hd0, h1⟩ := hp
  rw [List.mem_map] at h1
  obtain ⟨d1, hd1, rfl⟩ := h1
  rw [List.mem_eraseDups, List.mem_flatMap]
  refine ⟨d1, hd1, ?_⟩
  rw [List.mem_map]
  refine ⟨d0, hd0, ?_⟩
  simp only [ffPair, negPair, Prod.mk.injEq]
  constructor <;> omega

theorem neg_mem_tablePairs_gg (b : Nat) (pi e : Nat → Nat) :
    ∀ p ∈ tablePairs b (ggPair pi e), negPair p ∈ tablePairs b (ggPair pi e) := by
  intro p hp
  unfold tablePairs at hp ⊢
  rw [List.mem_eraseDups, List.mem_flatMap] at hp
  obtain ⟨d0, hd0, h1⟩ := hp
  rw [List.mem_map] at h1
  obtain ⟨d1, hd1, rfl⟩ := h1
  rw [List.mem_eraseDups, List.mem_flatMap]
  refine ⟨d1, hd1, ?_⟩
  rw [List.mem_map]
  refine ⟨d0, hd0, ?_⟩
  simp only [ggPair, negPair, Prod.mk.injEq]
  constructor <;> omega

/-- **Corollary 4b (Zero-Boilerplate `METH-43` Bound Directly from `tablePairs`):**
    For ANY valid `(b, pi, e)` and EVERY `k ≥ 1`,
      `S(2 b^k) ≤ ((tablePairs b (ffPair pi e)).length ^ k - 1) / 2 +
                   ((tablePairs b (ggPair pi e)).length ^ k - 1) / 2 +
                    (tablePairs b (gfPair pi e)).length ^ k + 2 * b ^ k`! -/
theorem minDigit_tablePairs_bound (b k : Nat) (hk : 1 ≤ k) (pi e : Nat → Nat)
    (hpat : ValidPattern b pi e) :
    distinctSumCount (2 * b ^ k) (minDigitSeq b k pi e) ≤
      ((tablePairs b (ffPair pi e)).length ^ k - 1) / 2 +
      ((tablePairs b (ggPair pi e)).length ^ k - 1) / 2 +
      (tablePairs b (gfPair pi e)).length ^ k + 2 * b ^ k :=
  minDigit_subquadratic_bound b k hk pi e hpat
    (tablePairs b (ffPair pi e)) (tablePairs b (ggPair pi e)) (tablePairs b (gfPair pi e))
    (nodup_eraseDups_gen _) (zero_mem_tablePairs_ff b hpat.1 pi e) (neg_mem_tablePairs_ff b pi e)
    (mem_tablePairs b (ffPair pi e))
    (nodup_eraseDups_gen _) (zero_mem_tablePairs_gg b hpat.1 pi e) (neg_mem_tablePairs_gg b pi e)
    (mem_tablePairs b (ggPair pi e))
    (mem_tablePairs b (gfPair pi e))

/-- Helper: check `ValidPattern` via finite `Bool` predicate (checked by kernel `decide`). -/
def checkValidPattern (b : Nat) (pi e : Nat → Nat) : Bool :=
  decide (2 ≤ b) &&
  (List.range b).all (fun d => decide (pi d < b)) &&
  (List.range b).all (fun d1 => (List.range b).all (fun d2 => decide (pi d1 = pi d2 → d1 = d2))) &&
  (List.range b).all (fun v => (List.range b).any (fun d => decide (pi d = v))) &&
  (List.range (b - 1)).all (fun d => decide (1 ≤ e d ∧ e d < b)) &&
  (List.range (b - 1)).all (fun d1 => (List.range (b - 1)).all (fun d2 => decide (e d1 = e d2 → d1 = d2))) &&
  (List.range (b - 1)).all (fun v => (List.range (b - 1)).any (fun d => decide (e d = v + 1)))

theorem validPattern_of_check (b : Nat) (pi e : Nat → Nat) (h : checkValidPattern b pi e = true) :
    ValidPattern b pi e := by
  unfold checkValidPattern at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hpi1⟩, hpi2⟩, hpi3⟩, he1⟩, he2⟩, he3⟩ := h
  refine ⟨hb, hpi1, fun d1 d2 h1 h2 => hpi2 d1 h1 d2 h2, hpi3, he1,
    fun d1 d2 h1 h2 => he2 d1 h1 d2 h2, ?_⟩
  intro v hv1 hv2
  obtain ⟨d, hd, hed⟩ := he3 (v - 1) (by omega)
  exact ⟨d, hd, by omega⟩

/-! ### 4.2 Bridge to `5:3` (`FixedParityZero`), Flat Pair-Sum Floor Sandwich (`FAM-148`), & Unified Concrete Corollaries -/

theorem sumTo_eq_zero_mem (f : Nat → Nat) : ∀ n i, i < n → sumTo f n = 0 → f i = 0
  | 0, _, hi, _ => by omega
  | n + 1, i, hi, h0 => by
    simp only [sumTo] at h0
    by_cases hlt : i < n
    · exact sumTo_eq_zero_mem f n i hlt (by omega)
    · have : i = n := by omega
      subst this; omega

/-- **Bridge (`fixedParityZero_of_pairDefect_two_zero` — Scope `ALL`):**
    Any sequence with `pairDefect 2 n π = 0` satisfies `FixedParityZero n π` (`5:3`):
    every even value sits at an even prefix sum. -/
theorem fixedParityZero_of_pairDefect_two_zero (n : Nat) (π : Nat → Nat)
    (hdef : pairDefect 2 n π = 0) : FixedParityZero n π := by
  intro i hi hev
  have hko : keepOut 2 n π = 0 := by unfold pairDefect at hdef; omega
  unfold keepOut at hko
  have hterm := sumTo_eq_zero_mem _ n i hi hko
  by_cases hpre : rangeSum π 0 i % 2 = 0
  · exact hpre
  · exfalso
    simp [hev, hpre] at hterm

/-- **Corollary (`digitLane_even_M_five_three` — Scope `DESIGN`):**
    For EVERY `B ≥ 1`, EVERY even period `M ≥ 2` (`2 ∣ M`), and ANY valid upper `(V, Y)`,
    `digitLaneSeq B M V Y` is strictly `5:3` (`FixedParityZero`). -/
theorem digitLane_even_M_five_three (B M : Nat) (hB : 1 ≤ B) (hM : 2 ≤ M) (h2M : 2 ∣ M)
    (V Y : Nat → Nat) (hVY : ValidUpperVY B V Y) :
    FixedParityZero (2 * B * M) (digitLaneSeq B M V Y) :=
  fixedParityZero_of_pairDefect_two_zero (2 * B * M) (digitLaneSeq B M V Y)
    ((digitLane_zero_defect_and_divisors B M hB hM V Y hVY).2 2 (by omega) h2M).1

theorem nodup_map_on_gen {α β : Type} (f : α → β) :
    ∀ {l : List α}, l.Nodup → (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => by simp
  | x :: xs, hnd, hinj => by
    have ⟨hnx, hndxs⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on_gen f hndxs (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, heq⟩ := hmem
    have : y = x := hinj y x (List.mem_cons_of_mem x hy) (List.mem_cons_self ..) heq
    subst this; exact hnx hy

/-- **Theorem 5a (`flat_pair_sum_lower_bound` — Scope `PAIRED`, machine-checking `FAM-148`'s flat floor):**
    Every permutation `π` of `{1, …, 2m}` arranged in adjacent pairs of constant sum `2m + 1`
    satisfies `m * (m + 1) ≤ distinctSumCount (2 * m) π`, i.e., `S(n) ≥ n²/4 + n/2`. -/
theorem flat_pair_sum_lower_bound (m : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (hpair : ∀ j, j < m → π (2 * j) + π (2 * j + 1) = 2 * m + 1) :
    m * (m + 1) ≤ distinctSumCount (2 * m) π := by
  have hpairs : ∀ a d, a + d ≤ m → rangeSum π (2 * a) (2 * d) = d * (2 * m + 1) := by
    intro a d
    induction d with
    | zero => intro _; simp [rangeSum]
    | succ d ih =>
      intro had
      have h2d : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
      rw [h2d, rangeSum, rangeSum, ih (by omega)]
      have e1 : 2 * a + 2 * d = 2 * (a + d) := by omega
      have e2 : 2 * a + (2 * d + 1) = 2 * (a + d) + 1 := by omega
      rw [e1, e2]
      have hadd := hpair (a + d) (by omega)
      rw [Nat.succ_mul d (2 * m + 1)]
      omega
  let block : Nat → List (Nat × Nat) := fun k =>
    ((List.range (k + 1)).map fun j => (j, 2 * k)) ++
    ((List.range (m - k)).map fun j => (j, 2 * k + 1))
  let pairs : List (Nat × Nat) := (List.range m).flatMap block
  let val : Nat × Nat → Nat := fun p => p.1 * (2 * m + 1) + π p.2
  have hblock_len : ∀ k, k < m → (block k).length = m + 1 := by
    intro k hk
    simp only [block, List.length_append, List.length_map, List.length_range]
    omega
  have hlen_fm : ∀ (l : List Nat), (∀ k ∈ l, (block k).length = m + 1) →
      (l.flatMap block).length = l.length * (m + 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hx
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hx x (List.mem_cons_self ..), ih (fun k hk => hx k (List.mem_cons_of_mem x hk)),
          Nat.succ_mul, Nat.add_comm]
  have hpairs_len : pairs.length = m * (m + 1) := by
    have h := hlen_fm (List.range m) (fun k hk => hblock_len k (List.mem_range.mp hk))
    simpa [pairs, List.length_range] using h
  have hblock_div : ∀ k p, p ∈ block k → p.2 / 2 = k := by
    intro k p hp_mem
    simp only [block, List.mem_append, List.mem_map, List.mem_range] at hp_mem
    rcases hp_mem with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> omega
  have hblock_nd : ∀ k, (block k).Nodup := by
    intro k
    simp only [block]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_on_gen (fun j => (j, 2 * k)) (List.nodup_range (n := k + 1)) (fun a b _ _ h => by injection h)
    · exact nodup_map_on_gen (fun j => (j, 2 * k + 1)) (List.nodup_range (n := m - k)) (fun a b _ _ h => by injection h)
    · intro u hu v hv heq
      subst heq
      rw [List.mem_map] at hu hv
      obtain ⟨j1, _, h1⟩ := hu
      obtain ⟨j2, _, h2⟩ := hv
      have : (j1, 2 * k).2 = (j2, 2 * k + 1).2 := by rw [h1, h2]
      dsimp at this; omega
  have hnd_fm : ∀ (l : List Nat), l.Nodup → (l.flatMap block).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      have ⟨hnx, hndxs⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨hblock_nd x, ih hndxs, ?_⟩
      intro u hu v hv heq
      subst heq
      rw [List.mem_flatMap] at hv
      obtain ⟨y, hy, hvy⟩ := hv
      have hx : u.2 / 2 = x := hblock_div x u hu
      have hy' : u.2 / 2 = y := hblock_div y u hvy
      have : x = y := by omega
      subst this; exact hnx hy
  have hpairs_nd : pairs.Nodup := hnd_fm (List.range m) (List.nodup_range (n := m))
  have hpairs_lt : ∀ p ∈ pairs, p.2 < 2 * m := by
    intro p hp_mem
    simp only [pairs, List.mem_flatMap, List.mem_range, block, List.mem_append, List.mem_map] at hp_mem
    obtain ⟨k, hk, hmem⟩ := hp_mem
    rcases hmem with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> omega
  have hW_nd : (pairs.map val).Nodup := by
    apply nodup_map_on_gen val hpairs_nd
    intro p1 p2 hp1 hp2 heq
    have hlt1 := hpairs_lt p1 hp1
    have hlt2 := hpairs_lt p2 hp2
    have hb1 := hp.1 p1.2 hlt1
    have hb2 := hp.1 p2.2 hlt2
    dsimp [val] at heq
    have hj_eq : p1.1 = p2.1 := by
      by_cases hlt : p1.1 < p2.1
      · exfalso
        have hstep : (p1.1 + 1) * (2 * m + 1) ≤ p2.1 * (2 * m + 1) :=
          Nat.mul_le_mul_right (2 * m + 1) (by omega)
        rw [Nat.succ_mul p1.1 (2 * m + 1)] at hstep
        omega
      · by_cases hgt : p2.1 < p1.1
        · exfalso
          have hstep : (p2.1 + 1) * (2 * m + 1) ≤ p1.1 * (2 * m + 1) :=
            Nat.mul_le_mul_right (2 * m + 1) (by omega)
          rw [Nat.succ_mul p2.1 (2 * m + 1)] at hstep
          omega
        · omega
    have hpi_eq : π p1.2 = π p2.2 := by rw [hj_eq] at heq; omega
    have hi_eq : p1.2 = p2.2 := hp.2.1 p1.2 p2.2 hlt1 hlt2 hpi_eq
    cases p1; cases p2; simp at hj_eq hi_eq; simp [hj_eq, hi_eq]
  have hsub : ∀ s ∈ pairs.map val, s ∈ (allConsecSums (2 * m) π).eraseDups := by
    intro s hs
    rw [List.mem_map] at hs
    obtain ⟨p, hp_mem, rfl⟩ := hs
    rw [List.mem_eraseDups]
    simp only [pairs, List.mem_flatMap, List.mem_range, block, List.mem_append, List.mem_map] at hp_mem
    obtain ⟨k, hk, hmem⟩ := hp_mem
    rcases hmem with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · -- Family A: `segSum π (2 * (k - j)) (2 * (k - j) + 2 * j) = j * (2m + 1) + π (2k)`
      simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨2 * (k - j), by omega, 2 * j, by omega, ?_⟩
      have hlen : 2 * (k - j) + 2 * j + 1 - 2 * (k - j) = 2 * j + 1 := by omega
      have hidx : 2 * (k - j) + 2 * j = 2 * k := by omega
      simp only [segSum]
      rw [hlen]
      simp only [rangeSum, hidx, val]
      rw [hpairs (k - j) j (by omega)]
    · -- Family B: `segSum π (2 * k + 1) ((2 * k + 1) + 2 * j) = j * (2m + 1) + π (2k + 1)`
      simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨2 * k + 1, by omega, 2 * j, by omega, ?_⟩
      have hlen : (2 * k + 1) + 2 * j + 1 - (2 * k + 1) = 1 + 2 * j := by omega
      have hidx : (2 * k + 1) + 1 = 2 * (k + 1) := by omega
      simp only [segSum]
      rw [hlen]
      simp only [val]
      rw [rangeSum_add, hidx, hpairs (k + 1) j (by omega)]
      simp only [rangeSum, Nat.add_zero]
      omega
  have hle := length_le_of_nodup_subset hW_nd hsub
  rw [List.length_map, hpairs_len] at hle
  exact hle

/-- **Corollary 5b (`flat_pair_sum_sandwich` — Scope `PAIRED`, combining `FAM-148` + `CNT-12`):**
    Every constant-pair-sum `2m + 1` permutation of `{1, …, 2m}` satisfies the complete Lean sandwich:
      `n²/4 + n/2 ≤ S(n) ≤ n²/3 + 5n/4 + 2/3`. -/
theorem flat_pair_sum_sandwich (m : Nat) (π : Nat → Nat) (hp : IsPerm (2 * m) π)
    (hpair : ∀ j, j < m → π (2 * j) + π (2 * j + 1) = 2 * m + 1) :
    3 * ((2 * m) * (2 * m)) + 6 * (2 * m) ≤ 12 * distinctSumCount (2 * m) π ∧
    12 * distinctSumCount (2 * m) π ≤ 4 * ((2 * m) * (2 * m)) + 15 * (2 * m) + 8 := by
  have hlo := flat_pair_sum_lower_bound m π hp hpair
  have hhi := const_pair_one_third m π hp hpair
  have hmul : 3 * ((2 * m) * (2 * m)) + 6 * (2 * m) = 12 * (m * (m + 1)) := by
    have e1 : (2 * m) * (2 * m) = 4 * (m * m) := by
      calc (2 * m) * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (m * m)) := by rw [← Nat.mul_assoc m 2 m, Nat.mul_comm m 2, Nat.mul_assoc]
        _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
    rw [e1, Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨by rw [hmul]; exact Nat.mul_le_mul_left 12 hlo, hhi⟩

/-! ### 4.3 Concrete Unified Corollaries (`PATTERNS[3, 6, 7, 8, 10, 14]`) & `5:3` No-Quadratic-Floor -/

def pat3_pi : Nat → Nat | 0 => 0 | 1 => 2 | 2 => 1 | _ => 0
def pat3_e  : Nat → Nat | 0 => 2 | 1 => 1 | _ => 0

def pat6_pi : Nat → Nat | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | _ => 0
def pat6_e  : Nat → Nat | 0 => 5 | 1 => 4 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 0

def pat7_pi : Nat → Nat | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 6 | 5 => 5 | 6 => 4 | _ => 0
def pat7_e  : Nat → Nat | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 1 | 5 => 2 | _ => 0

def pat8_pi : Nat → Nat | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 4 | 4 => 6 | 5 => 7 | 6 => 3 | 7 => 2 | _ => 0
def pat8_e  : Nat → Nat | 0 => 7 | 1 => 6 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 4 | 6 => 5 | _ => 0

def pat10_pi : Nat → Nat
  | 0 => 8 | 1 => 9 | 2 => 7 | 3 => 6 | 4 => 1 | 5 => 0 | 6 => 2 | 7 => 3 | 8 => 5 | 9 => 4 | _ => 0
def pat10_e : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 9 | 5 => 8 | 6 => 7 | 7 => 6 | 8 => 5 | _ => 0

def pat14_pi : Nat → Nat
  | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 9 | 4 => 10 | 5 => 11 | 6 => 13
  | 7 => 12 | 8 => 5 | 9 => 4 | 10 => 3 | 11 => 0 | 12 => 1 | 13 => 2 | _ => 0
def pat14_e : Nat → Nat
  | 0 => 6 | 1 => 7 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 1
  | 7 => 8 | 8 => 9 | 9 => 10 | 10 => 11 | 11 => 13 | 12 => 12 | _ => 0

private theorem pat3_valid : ValidPattern 3 pat3_pi pat3_e :=
  validPattern_of_check 3 pat3_pi pat3_e (by decide)

private theorem pat6_valid : ValidPattern 6 pat6_pi pat6_e :=
  validPattern_of_check 6 pat6_pi pat6_e (by decide)

private theorem pat7_valid : ValidPattern 7 pat7_pi pat7_e :=
  validPattern_of_check 7 pat7_pi pat7_e (by decide)

private theorem pat8_valid : ValidPattern 8 pat8_pi pat8_e :=
  validPattern_of_check 8 pat8_pi pat8_e (by decide)

private theorem pat10_valid : ValidPattern 10 pat10_pi pat10_e :=
  validPattern_of_check 10 pat10_pi pat10_e (by decide)

private theorem pat14_valid : ValidPattern 14 pat14_pi pat14_e :=
  validPattern_of_check 14 pat14_pi pat14_e (by decide)

/-- **Unified Base-3 Interior Zero-Defect Corollary (`O(n^{1.8928})`):**
    For EVERY `k ≥ 1`, `minDigitSeq 3 k pat3_pi pat3_e` is a permutation of `{1, …, 2·3^k}` with:
    (1) `pairDefect 3 = 0` (exact `AtomQ 3` factorization);
    (2) `keepOut (3^r) = 0` for EVERY `1 ≤ r ≤ k`;
    (3) `24 · S ≤ 10 n² + 12 n` (`5/12 < REL-3` from `QColourAtomicDefect`);
    (4) `S ≤ (7^k - 1)/2 + (7^k - 1)/2 + 8^k + 2·3^k = O(n^{log_3 8}) = O(n^{1.8928})`. -/
theorem base3_zero_defect_subquadratic (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 3 ^ k) (minDigitSeq 3 k pat3_pi pat3_e) ∧
    pairDefect 3 (2 * 3 ^ k) (minDigitSeq 3 k pat3_pi pat3_e) = 0 ∧
    (∀ r, 1 ≤ r → r ≤ k → keepOut (3 ^ r) (2 * 3 ^ k) (minDigitSeq 3 k pat3_pi pat3_e) = 0) ∧
    24 * distinctSumCount (2 * 3 ^ k) (minDigitSeq 3 k pat3_pi pat3_e) ≤
      10 * (2 * 3 ^ k) * (2 * 3 ^ k) + 12 * (2 * 3 ^ k) ∧
    distinctSumCount (2 * 3 ^ k) (minDigitSeq 3 k pat3_pi pat3_e) ≤
      (7 ^ k - 1) / 2 + (7 ^ k - 1) / 2 + 8 ^ k + 2 * 3 ^ k := by
  have hp := minDigit_isPerm 3 k pat3_pi pat3_e pat3_valid
  have hd1 : pairDefect 3 (2 * 3) (minDigitSeq 3 1 pat3_pi pat3_e) = 0 := by decide
  have hd3 : pairDefect 3 (2 * 3 ^ k) (minDigitSeq 3 k pat3_pi pat3_e) = 0 := by
    have hsc := (minDigit_defect_period_scale 3 k 3 hk (by omega) (Nat.dvd_refl 3) pat3_pi pat3_e pat3_valid).2.2.2.2
    rw [hsc, hd1, Nat.mul_zero]
  have hko : ∀ r, 1 ≤ r → r ≤ k → keepOut (3 ^ r) (2 * 3 ^ k) (minDigitSeq 3 k pat3_pi pat3_e) = 0 :=
    fun r hr1 hrk => minDigit_keepOut_pow_zero 3 k r 1 hr1 hrk pat3_pi pat3_e pat3_valid (by decide) (by decide) (by decide)
  have hn3 : 2 * 3 ^ k = 3 * (2 * 3 ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_comm (2 * 3 ^ m) 3]
  have hcap : 24 * distinctSumCount (2 * 3 ^ k) (minDigitSeq 3 k pat3_pi pat3_e) ≤
      10 * (2 * 3 ^ k) * (2 * 3 ^ k) + 12 * (2 * 3 ^ k) := by
    rw [hn3] at hp hd3 ⊢
    have h := (extreme_q_colour_cap_and_decomp 3 (2 * 3 ^ (k - 1)) (by omega) (minDigitSeq 3 k pat3_pi pat3_e) hp hd3).2
    simpa [Nat.mul_assoc] using h
  have hff : (tablePairs 3 (ffPair pat3_pi pat3_e)).length = 7 := by decide
  have hgg : (tablePairs 3 (ggPair pat3_pi pat3_e)).length = 7 := by decide
  have hgf : (tablePairs 3 (gfPair pat3_pi pat3_e)).length = 8 := by decide
  have hsub := minDigit_tablePairs_bound 3 k hk pat3_pi pat3_e pat3_valid
  rw [hff, hgg, hgf] at hsub
  exact ⟨hp, hd3, hko, hcap, hsub⟩

/-- **Unified `PATTERNS[6]` Corollary (`D_2 = D_3 = D_6 = 0`, strictly `5:3`, `O(n^{1.8394})`):**
    For EVERY `k ≥ 1`, `PATTERNS[6]` is simultaneously `IsPerm (2·6^k)`, strictly `5:3`
    (`FixedParityZero`), zero-defect at `q = 2, 3, 6`, `keepOut (6^r) = 0` for all `1 ≤ r ≤ k`,
    capped at `48 S ≤ 19 n² + 24 n` (`19/48 < REL-3`), and bounded by
    `S ≤ (23^k - 1)/2 + (25^k - 1)/2 + 27^k + 2·6^k = O(n^{1.8394})`. -/
theorem base6_pattern_unified (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) ∧
    FixedParityZero (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) ∧
    pairDefect 2 (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) = 0 ∧
    pairDefect 3 (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) = 0 ∧
    pairDefect 6 (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) = 0 ∧
    (∀ r, 1 ≤ r → r ≤ k → keepOut (6 ^ r) (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) = 0) ∧
    48 * distinctSumCount (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) ≤
      19 * (2 * 6 ^ k) * (2 * 6 ^ k) + 24 * (2 * 6 ^ k) ∧
    distinctSumCount (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) ≤
      (23 ^ k - 1) / 2 + (25 ^ k - 1) / 2 + 27 ^ k + 2 * 6 ^ k := by
  have hp := minDigit_isPerm 6 k pat6_pi pat6_e pat6_valid
  have hd1 : pairDefect 6 (2 * 6) (minDigitSeq 6 1 pat6_pi pat6_e) = 0 := by decide
  have hd6 : pairDefect 6 (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) = 0 := by
    have hsc := (minDigit_defect_period_scale 6 k 6 hk (by omega) (Nat.dvd_refl 6) pat6_pi pat6_e pat6_valid).2.2.2.2
    rw [hsc, hd1, Nat.mul_zero]
  have hd2 : pairDefect 2 (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) = 0 :=
    zero_defect_divisor_heredity 6 2 (2 * 6 ^ k) (by omega) (by omega) (by decide) _ hd6
  have hd3 : pairDefect 3 (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) = 0 :=
    zero_defect_divisor_heredity 6 3 (2 * 6 ^ k) (by omega) (by omega) (by decide) _ hd6
  have h53 := fixedParityZero_of_pairDefect_two_zero (2 * 6 ^ k) _ hd2
  have hko : ∀ r, 1 ≤ r → r ≤ k → keepOut (6 ^ r) (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) = 0 :=
    fun r hr1 hrk => minDigit_keepOut_pow_zero 6 k r 2 hr1 hrk pat6_pi pat6_e pat6_valid (by decide) (by decide) (by decide)
  have hn6 : 2 * 6 ^ k = 6 * (2 * 6 ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_comm (2 * 6 ^ m) 6]
  have hcap : 48 * distinctSumCount (2 * 6 ^ k) (minDigitSeq 6 k pat6_pi pat6_e) ≤
      19 * (2 * 6 ^ k) * (2 * 6 ^ k) + 24 * (2 * 6 ^ k) := by
    rw [hn6] at hp hd6 ⊢
    have h := (extreme_q_colour_cap_and_decomp 6 (2 * 6 ^ (k - 1)) (by omega) (minDigitSeq 6 k pat6_pi pat6_e) hp hd6).2
    simpa [Nat.mul_assoc] using h
  have hff : (tablePairs 6 (ffPair pat6_pi pat6_e)).length = 23 := by decide
  have hgg : (tablePairs 6 (ggPair pat6_pi pat6_e)).length = 25 := by decide
  have hgf : (tablePairs 6 (gfPair pat6_pi pat6_e)).length = 27 := by decide
  have hsub := minDigit_tablePairs_bound 6 k hk pat6_pi pat6_e pat6_valid
  rw [hff, hgg, hgf] at hsub
  exact ⟨hp, h53, hd2, hd3, hd6, hko, hcap, hsub⟩

/-- **Unified `PATTERNS[7]` Corollary (`D_7 = 0`, `O(n^{1.8271})`):**
    For EVERY `k ≥ 1`, `PATTERNS[7]` has `pairDefect 7 = 0`, `keepOut (7^r) = 0` for all `1 ≤ r ≤ k`,
    `56 S ≤ 22 n² + 28 n` (`11/28 < REL-3`), and
    `S ≤ (29^k - 1)/2 + (33^k - 1)/2 + 35^k + 2·7^k = O(n^{1.8271})`. -/
theorem base7_pattern_unified (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 7 ^ k) (minDigitSeq 7 k pat7_pi pat7_e) ∧
    pairDefect 7 (2 * 7 ^ k) (minDigitSeq 7 k pat7_pi pat7_e) = 0 ∧
    (∀ r, 1 ≤ r → r ≤ k → keepOut (7 ^ r) (2 * 7 ^ k) (minDigitSeq 7 k pat7_pi pat7_e) = 0) ∧
    56 * distinctSumCount (2 * 7 ^ k) (minDigitSeq 7 k pat7_pi pat7_e) ≤
      22 * (2 * 7 ^ k) * (2 * 7 ^ k) + 28 * (2 * 7 ^ k) ∧
    distinctSumCount (2 * 7 ^ k) (minDigitSeq 7 k pat7_pi pat7_e) ≤
      (29 ^ k - 1) / 2 + (33 ^ k - 1) / 2 + 35 ^ k + 2 * 7 ^ k := by
  have hp := minDigit_isPerm 7 k pat7_pi pat7_e pat7_valid
  have hd1 : pairDefect 7 (2 * 7) (minDigitSeq 7 1 pat7_pi pat7_e) = 0 := by decide
  have hd7 : pairDefect 7 (2 * 7 ^ k) (minDigitSeq 7 k pat7_pi pat7_e) = 0 := by
    have hsc := (minDigit_defect_period_scale 7 k 7 hk (by omega) (Nat.dvd_refl 7) pat7_pi pat7_e pat7_valid).2.2.2.2
    rw [hsc, hd1, Nat.mul_zero]
  have hko : ∀ r, 1 ≤ r → r ≤ k → keepOut (7 ^ r) (2 * 7 ^ k) (minDigitSeq 7 k pat7_pi pat7_e) = 0 :=
    fun r hr1 hrk => minDigit_keepOut_pow_zero 7 k r 4 hr1 hrk pat7_pi pat7_e pat7_valid (by decide) (by decide) (by decide)
  have hn7 : 2 * 7 ^ k = 7 * (2 * 7 ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_comm (2 * 7 ^ m) 7]
  have hcap : 56 * distinctSumCount (2 * 7 ^ k) (minDigitSeq 7 k pat7_pi pat7_e) ≤
      22 * (2 * 7 ^ k) * (2 * 7 ^ k) + 28 * (2 * 7 ^ k) := by
    rw [hn7] at hp hd7 ⊢
    have h := (extreme_q_colour_cap_and_decomp 7 (2 * 7 ^ (k - 1)) (by omega) (minDigitSeq 7 k pat7_pi pat7_e) hp hd7).2
    simpa [Nat.mul_assoc] using h
  have hff : (tablePairs 7 (ffPair pat7_pi pat7_e)).length = 29 := by decide
  have hgg : (tablePairs 7 (ggPair pat7_pi pat7_e)).length = 33 := by decide
  have hgf : (tablePairs 7 (gfPair pat7_pi pat7_e)).length = 35 := by decide
  have hsub := minDigit_tablePairs_bound 7 k hk pat7_pi pat7_e pat7_valid
  rw [hff, hgg, hgf] at hsub
  exact ⟨hp, hd7, hko, hcap, hsub⟩

/-- **Unified `PATTERNS[8]` Corollary (`BND-25` Exhaustive Record `O(n^{1.8088})`, strictly `5:3`, `relaxation_q4`):**
    For EVERY `k ≥ 1`, `PATTERNS[8]` is simultaneously:
    (1) `IsPerm (2·8^k)` and strictly `5:3` (`FixedParityZero`, `pairDefect 2 = 0`);
    (2) exact `pairDefect 4 = pairDefect 8 = 2·8^(k-1) = n/8 ≤ 0.136 n` (triggering `QColourAtomicDefect.relaxation_q4`
        strictly `< REL-3 = 0.437241` for EVERY `k ≥ 1`);
    (3) `keepOut (8^r) = 0` for EVERY `1 ≤ r ≤ k`;
    (4) `S ≤ (43^k - 1)/2 + (39^k - 1)/2 + 42^k + 2·8^k = O(n^{log_8 43}) = O(n^{1.8088})`. -/
theorem base8_pattern_unified (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) ∧
    FixedParityZero (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) ∧
    pairDefect 2 (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) = 0 ∧
    pairDefect 4 (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) = 2 * 8 ^ (k - 1) ∧
    pairDefect 8 (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) = 2 * 8 ^ (k - 1) ∧
    96000000 * distinctSumCount (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) ≤
      41968064 * ((2 * 8 ^ k) * (2 * 8 ^ k)) + 84000000 * (2 * 8 ^ k) + 36000000 ∧
    (∀ r, 1 ≤ r → r ≤ k → keepOut (8 ^ r) (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) = 0) ∧
    distinctSumCount (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) ≤
      (43 ^ k - 1) / 2 + (39 ^ k - 1) / 2 + 42 ^ k + 2 * 8 ^ k := by
  have hp := minDigit_isPerm 8 k pat8_pi pat8_e pat8_valid
  have hd2_1 : pairDefect 2 (2 * 8) (minDigitSeq 8 1 pat8_pi pat8_e) = 0 := by decide
  have hd4_1 : pairDefect 4 (2 * 8) (minDigitSeq 8 1 pat8_pi pat8_e) = 2 := by decide
  have hd8_1 : pairDefect 8 (2 * 8) (minDigitSeq 8 1 pat8_pi pat8_e) = 2 := by decide
  have hd2 : pairDefect 2 (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) = 0 := by
    have hsc := (minDigit_defect_period_scale 8 k 2 hk (by omega) (by decide) pat8_pi pat8_e pat8_valid).2.2.2.2
    rw [hsc, hd2_1, Nat.mul_zero]
  have hd4 : pairDefect 4 (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) = 2 * 8 ^ (k - 1) := by
    have hsc := (minDigit_defect_period_scale 8 k 4 hk (by omega) (by decide) pat8_pi pat8_e pat8_valid).2.2.2.2
    rw [hsc, hd4_1, Nat.mul_comm]
  have hd8 : pairDefect 8 (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) = 2 * 8 ^ (k - 1) := by
    have hsc := (minDigit_defect_period_scale 8 k 8 hk (by omega) (Nat.dvd_refl 8) pat8_pi pat8_e pat8_valid).2.2.2.2
    rw [hsc, hd8_1, Nat.mul_comm]
  have h53 := fixedParityZero_of_pairDefect_two_zero (2 * 8 ^ k) _ hd2
  have hn4 : 2 * 8 ^ k = 4 * (4 * 8 ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    omega
  have hrel4 : 96000000 * distinctSumCount (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) ≤
      41968064 * ((2 * 8 ^ k) * (2 * 8 ^ k)) + 84000000 * (2 * 8 ^ k) + 36000000 := by
    have hsmall : 1000 * pairDefect 4 (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) ≤ 136 * (2 * 8 ^ k) := by
      rw [hd4, hn4]; omega
    rw [hn4] at hp hsmall ⊢
    exact (relaxation_q4 (4 * 8 ^ (k - 1)) (minDigitSeq 8 k pat8_pi pat8_e) hp hsmall).1
  have hko : ∀ r, 1 ≤ r → r ≤ k → keepOut (8 ^ r) (2 * 8 ^ k) (minDigitSeq 8 k pat8_pi pat8_e) = 0 :=
    fun r hr1 hrk => minDigit_keepOut_pow_zero 8 k r 5 hr1 hrk pat8_pi pat8_e pat8_valid (by decide) (by decide) (by decide)
  have hff : (tablePairs 8 (ffPair pat8_pi pat8_e)).length = 43 := by decide
  have hgg : (tablePairs 8 (ggPair pat8_pi pat8_e)).length = 39 := by decide
  have hgf : (tablePairs 8 (gfPair pat8_pi pat8_e)).length = 42 := by decide
  have hsub := minDigit_tablePairs_bound 8 k hk pat8_pi pat8_e pat8_valid
  rw [hff, hgg, hgf] at hsub
  exact ⟨hp, h53, hd2, hd4, hd8, hrel4, hko, hsub⟩

/-- **Unified `PATTERNS[10]` Corollary (Strictly `5:3`, `O(n^{1.8062})`, settling `FAM-148`'s `5:3` floor question):**
    For EVERY `k ≥ 1`, `PATTERNS[10]` is strictly `5:3` (`FixedParityZero`, `pairDefect 2 = 0`),
    has `keepOut (10^r) = 0` for all `1 ≤ r ≤ k`, and satisfies
    `S ≤ (61^k - 1)/2 + (61^k - 1)/2 + 64^k + 2·10^k = O(n^{log_10 64}) = O(n^{1.8062})`. -/
theorem base10_pattern_unified (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 10 ^ k) (minDigitSeq 10 k pat10_pi pat10_e) ∧
    FixedParityZero (2 * 10 ^ k) (minDigitSeq 10 k pat10_pi pat10_e) ∧
    pairDefect 2 (2 * 10 ^ k) (minDigitSeq 10 k pat10_pi pat10_e) = 0 ∧
    (∀ r, 1 ≤ r → r ≤ k → keepOut (10 ^ r) (2 * 10 ^ k) (minDigitSeq 10 k pat10_pi pat10_e) = 0) ∧
    distinctSumCount (2 * 10 ^ k) (minDigitSeq 10 k pat10_pi pat10_e) ≤
      (61 ^ k - 1) / 2 + (61 ^ k - 1) / 2 + 64 ^ k + 2 * 10 ^ k := by
  have hp := minDigit_isPerm 10 k pat10_pi pat10_e pat10_valid
  have hd2_1 : pairDefect 2 (2 * 10) (minDigitSeq 10 1 pat10_pi pat10_e) = 0 := by decide
  have hd2 : pairDefect 2 (2 * 10 ^ k) (minDigitSeq 10 k pat10_pi pat10_e) = 0 := by
    have hsc := (minDigit_defect_period_scale 10 k 2 hk (by omega) (by decide) pat10_pi pat10_e pat10_valid).2.2.2.2
    rw [hsc, hd2_1, Nat.mul_zero]
  have h53 := fixedParityZero_of_pairDefect_two_zero (2 * 10 ^ k) _ hd2
  have hko : ∀ r, 1 ≤ r → r ≤ k → keepOut (10 ^ r) (2 * 10 ^ k) (minDigitSeq 10 k pat10_pi pat10_e) = 0 :=
    fun r hr1 hrk => minDigit_keepOut_pow_zero 10 k r 1 hr1 hrk pat10_pi pat10_e pat10_valid (by decide) (by decide) (by decide)
  have hff : (tablePairs 10 (ffPair pat10_pi pat10_e)).length = 61 := by decide
  have hgg : (tablePairs 10 (ggPair pat10_pi pat10_e)).length = 61 := by decide
  have hgf : (tablePairs 10 (gfPair pat10_pi pat10_e)).length = 64 := by decide
  have hsub := minDigit_tablePairs_bound 10 k hk pat10_pi pat10_e pat10_valid
  rw [hff, hgg, hgf] at hsub
  exact ⟨hp, h53, hd2, hko, hsub⟩

/-- **Unified `PATTERNS[14]` Corollary (`BND-25` Annealed Record `O(n^{1.7913})`):**
    For EVERY `k ≥ 1`, `PATTERNS[14]` is `IsPerm (2·14^k)`, has `keepOut (14^r) = 0` for all `1 ≤ r ≤ k`,
    and satisfies `S ≤ (113^k - 1)/2 + (107^k - 1)/2 + 112^k + 2·14^k = O(n^{log_14 113}) = O(n^{1.7913})`. -/
theorem base14_pattern_unified (k : Nat) (hk : 1 ≤ k) :
    IsPerm (2 * 14 ^ k) (minDigitSeq 14 k pat14_pi pat14_e) ∧
    (∀ r, 1 ≤ r → r ≤ k → keepOut (14 ^ r) (2 * 14 ^ k) (minDigitSeq 14 k pat14_pi pat14_e) = 0) ∧
    distinctSumCount (2 * 14 ^ k) (minDigitSeq 14 k pat14_pi pat14_e) ≤
      (113 ^ k - 1) / 2 + (107 ^ k - 1) / 2 + 112 ^ k + 2 * 14 ^ k := by
  have hp := minDigit_isPerm 14 k pat14_pi pat14_e pat14_valid
  have hko : ∀ r, 1 ≤ r → r ≤ k → keepOut (14 ^ r) (2 * 14 ^ k) (minDigitSeq 14 k pat14_pi pat14_e) = 0 :=
    fun r hr1 hrk => minDigit_keepOut_pow_zero 14 k r 6 hr1 hrk pat14_pi pat14_e pat14_valid (by decide) (by decide) (by decide)
  have hff : (tablePairs 14 (ffPair pat14_pi pat14_e)).length = 113 := by decide
  have hgg : (tablePairs 14 (ggPair pat14_pi pat14_e)).length = 107 := by decide
  have hgf : (tablePairs 14 (gfPair pat14_pi pat14_e)).length = 112 := by decide
  have hsub := minDigit_tablePairs_bound 14 k hk pat14_pi pat14_e pat14_valid
  rw [hff, hgg, hgf] at hsub
  exact ⟨hp, hko, hsub⟩

/-- **Corollary 5c (`five_three_no_quadratic_floor` — Scope `5:3`, settling `FAM-148`'s open question):**
    For EVERY `k ≥ 1` (so `n = 2·10^k = 4h` with `h = 5·10^(k-1)`), there exists a strictly `5:3`
    (`FixedParityZero`, `z_0 = 3h + 1`) permutation of `{1, …, 4h}` with
    `distinctSumCount (4h) π ≤ (61^k - 1)/2 + (61^k - 1)/2 + 64^k + 4h = O(n^{1.8062}) = o(n²)`.
    In particular, the `5:3` class has NO positive quadratic floor (`inf_{π ∈ 5:3} S(π)/n² = 0`). -/
theorem five_three_no_quadratic_floor (k : Nat) (hk : 1 ≤ k) :
    ∃ π : Nat → Nat,
      let h := 5 * 10 ^ (k - 1)
      IsPerm (4 * h) π ∧
      FixedParityZero (4 * h) π ∧
      clsQ 2 π 0 (4 * h + 1) = 3 * h + 1 ∧
      distinctSumCount (4 * h) π ≤ (61 ^ k - 1) / 2 + (61 ^ k - 1) / 2 + 64 ^ k + 4 * h := by
  have ⟨hp, h53, hd2, _, hsub⟩ := base10_pattern_unified k hk
  have hn : 2 * 10 ^ k = 4 * (5 * 10 ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    omega
  refine ⟨minDigitSeq 10 k pat10_pi pat10_e, ?_, ?_, ?_, ?_⟩
  · simpa [hn] using hp
  · simpa [hn] using h53
  · have hdef_id := defect_add_two_cls0 2 (by omega) (2 * 10 ^ k) (minDigitSeq 10 k pat10_pi pat10_e)
    have hkt : keepTotal 2 (2 * 10 ^ k) (minDigitSeq 10 k pat10_pi pat10_e) = 10 ^ k := by
      have hk2 := keepTotal_perm_mul 2 (10 ^ k) (by omega) (minDigitSeq 10 k pat10_pi pat10_e) hp
      exact hk2
    rw [hd2, hkt, hn] at hdef_id
    have hpow : 10 ^ k = 2 * (5 * 10 ^ (k - 1)) := by omega
    omega
  · simpa [hn] using hsub

/-! ## Axiom Audit -/

#print axioms zero_defect_divisor_heredity
#print axioms zero_defect_divisor_cap_and_decomp
#print axioms fixedParityZero_of_pairDefect_two_zero
#print axioms pair_sum_n_zero_defect
#print axioms flat_pair_sum_lower_bound
#print axioms flat_pair_sum_sandwich
#print axioms digitLane_isPerm
#print axioms digitLane_zero_defect_and_divisors
#print axioms digitLane_even_M_five_three
#print axioms digitLane_full_tower
#print axioms minDigit_isPerm
#print axioms minDigit_prefix_F
#print axioms minDigit_prefix_G
#print axioms minDigit_defect_period_scale
#print axioms minDigit_keepOut_b_iff
#print axioms minDigit_keepOut_pow_zero
#print axioms minDigit_zero_defect_b_iff
#print axioms minDigit_full_tower_zero_defect
#print axioms minDigit_subquadratic_bound
#print axioms minDigit_tablePairs_bound
#print axioms base3_zero_defect_subquadratic
#print axioms base6_pattern_unified
#print axioms base7_pattern_unified
#print axioms base8_pattern_unified
#print axioms base10_pattern_unified
#print axioms base14_pattern_unified
#print axioms five_three_no_quadratic_floor

end E34DigitAdditiveDefect

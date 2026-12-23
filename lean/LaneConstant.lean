/-
  Erdős Problem #34: Theorem 1 of `synthesis/digit_recurrence.md` in base 3 (2026-12-16, CNT-21).

  Scope `MIN-DESIGN` (`SCOPES.md` §6): the designs digit b=3 Kp=K of `synthesis/digit_lanes.py` (the pattern
  π = (2, 0, 1), e = (1, 2) of `min_digit.py`), with K upper levels and a lowest level of base M.  As a sequence this
  is `digitLaneSeq (3^K) M V Y` of `DigitAdditiveDefect.lean` (CNT-18), here `laneSeq K M`, of length n = 2·3^K·M,
  with 2·3^K lanes.  Section E carries it to `MIN-ALL`.

  Main theorem, `lane_constant`: for every K and every M ≥ 1,

      a_K·M² ≤ S ≤ a_K·M² + 2·9^K·(2M − 1) + 2·3^K·M,

  with S = `distinctSumCount n (laneSeq K M)` and a_K = |P_K| = `E34DigitRecurrence.a K` (CNT-20).  The same in n,
  `lane_constant_n`: a_K·n² ≤ 4·9^K·S ≤ a_K·n² + 2·3^K·(4·9^K + 2·3^K)·n.  So S/n² → a_K/(2·3^K)² as M → ∞, at every
  K: the constant of digit b=3 Kp=K is a_K/(2·3^K)², at the square and triangle level (primes 2 and 3), and with
  `a_rec` it follows a_(K+2) = 9a_(K+1) − 12a_K.

  The route (the sections below):
  A.  Prefix sums of the lane design for any tables V, Y (`lane_prefix`), and in base 3 (`F_eq`, `G_eq`): Lemma 1,
      F(u, d) = M·n·u + M·Φ(u) + n·d and G(u, d) = F(u, d) + M·V(u) + d + 1.
  B.  The point set: (L, A) ∈ P_K exactly when L = u − u′ and A = Φ(u) − Φ(u′) + V(u) for some u, u′ < 3^K (`link`).
  C.  The runs from an x to an x and from a y to a y: each has the value ±val(L, A, d, d′), with
      val = M(2·3^K·(ML + d − d′) + A) + d + 1 (`run_val`, `val_mem`).  Distinct (point, d, d′) give distinct |val|
      (`val_inj`, by `inj_core`): in base 3 every digit value φ(c) − φ(c′) + π(c) is in [0, 2], so 0 ≤ A ≤ 3^K − 1, and
      A = 3^K − 1 forces L ≥ 0 (`P_bounds`).  So the two signs share no value at all in base 3, and Lemma 3's carry
      search is not needed.  The lower bound is `lane_lower`.
  D.  Every run sum is in an explicit list (`run_cover`): the |val| above, the F-to-F and G-to-G differences
      (3^K·3^K·(2M − 1) each), and the n runs that end at the last term.  The upper bound is `lane_upper`.
  E.  `MIN-ALL`: `laneSeq K M` is a permutation for M ≥ 2 (`lane_isPerm`, from CNT-18's `digitLane_isPerm`), so
      `min_side_bound`: some permutation of 1…n, n = 2·3^K·M, has at most the upper bound of D.

  The definition was compared with the Python generator: `LaneConstantEval.lean` and
  `../synthesis/lane_constant_check.py` (`.log`) show that `laneSeq K M` is `cells_lanes.perm` of
  `digit_lanes.digit_lane_design(3, K)` with m = M − 1, term by term, for (K, M) = (1, 2), (1, 3), (1, 4), (2, 2),
  (2, 3), (3, 2), with the same distinct-sum counts.

  Core Lean 4.37 only (no Mathlib, no `sorry`, no `native_decide`).  Every theorem depends only on
  [propext, Classical.choice, Quot.sound].  Build the `.olean`s of `OEUpper`, `Layouts`, `PairedSplitBounds`,
  `FiveThreeTuples`, `MomentChirality`, `QColourMoment`, `QColourAtomicDefect`, `DigitAdditiveDefect` and
  `DigitRecurrence` into a folder outside the repo, then `LEAN_PATH=<folder> lean -M 4000 LaneConstant.lean`.
-/
import DigitAdditiveDefect
import DigitRecurrence

open E34OE E34DigitAdditiveDefect

namespace E34LaneConstant

/-! ### A. The prefix sums of the lane design (generic tables V, Y) -/

theorem divmod_pair (M u i : Nat) (hi : i < M) : (u * M + i) / M = u ∧ (u * M + i) % M = i := by
  have hM : 0 < M := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hi, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem lane_even (B M : Nat) (V Y : Nat → Nat) (u i : Nat) (hi : i < M) :
    digitLaneSeq B M V Y (2 * (u * M + i)) = M * V u + i + 1 := by
  obtain ⟨h3, h4⟩ := divmod_pair M u i hi
  have h1 : 2 * (u * M + i) % 2 = 0 := by omega
  have h2 : 2 * (u * M + i) / 2 = u * M + i := by omega
  simp only [digitLaneSeq, h1, h2, h3, h4, ↓reduceIte]
  split
  · omega
  · have : i = M - 1 := by omega
    subst this
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (V u) M]; omega

theorem lane_odd (B M : Nat) (V Y : Nat → Nat) (u i : Nat) (hi : i < M) :
    digitLaneSeq B M V Y (2 * (u * M + i) + 1) =
      if i < M - 1 then 2 * B * M - 1 - M * V u - i else Y u * M := by
  obtain ⟨h3, h4⟩ := divmod_pair M u i hi
  have h1 : (2 * (u * M + i) + 1) % 2 = 1 := by omega
  have h2 : (2 * (u * M + i) + 1) / 2 = u * M + i := by omega
  simp only [digitLaneSeq, h1, h2, h3, h4, Nat.one_ne_zero, ↓reduceIte]

/-- the regular pairs of a block sum to n = 2BM -/
theorem lane_pair_regular (B M : Nat) (V Y : Nat → Nat) (u i : Nat) (hi : i < M - 1) (hV : V u < B) :
    digitLaneSeq B M V Y (2 * (u * M + i)) + digitLaneSeq B M V Y (2 * (u * M + i) + 1) = 2 * B * M := by
  rw [lane_even B M V Y u i (by omega), lane_odd B M V Y u i (by omega), ite_eq_left_iff.mpr (fun h => absurd hi h)]
  have h1 : M * V u + M ≤ M * B := by
    have := Nat.mul_le_mul_left M (show V u + 1 ≤ B by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  have h2 : 2 * B * M = 2 * (M * B) := by rw [Nat.mul_comm M B, Nat.mul_assoc]
  rw [h2]; omega

theorem lane_pair_last (B M : Nat) (V Y : Nat → Nat) (u : Nat) (hM : 1 ≤ M) :
    digitLaneSeq B M V Y (2 * (u * M + (M - 1))) + digitLaneSeq B M V Y (2 * (u * M + (M - 1)) + 1)
      = M * (1 + V u + Y u) := by
  rw [lane_even B M V Y u (M - 1) (by omega), lane_odd B M V Y u (M - 1) (by omega), ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm (Y u) M]; omega

/-- METH-43's arrangement written with the tables (minDigitSeq for V = digitVal, Y = yVal) -/
def md (V Y : Nat → Nat) (idx : Nat) : Nat := if idx % 2 = 0 then 1 + V (idx / 2) else Y (idx / 2)

theorem md_pair (V Y : Nat → Nat) (u : Nat) : rangeSum (md V Y) 0 (2 * u + 2) = rangeSum (md V Y) 0 (2 * u) + (1 + V u + Y u) := by
  have e : 2 * u + 2 = 2 * u + 1 + 1 := rfl
  rw [e]
  simp only [rangeSum, Nat.zero_add, md]
  have h1 : 2 * u % 2 = 0 := by omega
  have h2 : 2 * u / 2 = u := by omega
  have h3 : (2 * u + 1) % 2 = 1 := by omega
  have h4 : (2 * u + 1) / 2 = u := by omega
  simp only [h1, h2, h3, h4, Nat.one_ne_zero, ↓reduceIte]; omega

theorem rangeSum_two (π : Nat → Nat) (u : Nat) : rangeSum π u 2 = π u + π (u + 1) := by
  simp [rangeSum]

/-- inside block u, the first d pairs (d ≤ M − 1) sum to n d -/
theorem lane_within (B M : Nat) (V Y : Nat → Nat) (u : Nat) (hV : V u < B) :
    ∀ d, d ≤ M - 1 → rangeSum (digitLaneSeq B M V Y) (2 * (u * M)) (2 * d) = 2 * B * M * d
  | 0, _ => rfl
  | d + 1, hd => by
    have ih := lane_within B M V Y u hV d (by omega)
    have e : 2 * (d + 1) = 2 * d + 1 + 1 := by omega
    rw [e]
    simp only [rangeSum]
    rw [ih]
    have p := lane_pair_regular B M V Y u d (by omega) hV
    have e1 : 2 * (u * M) + 2 * d = 2 * (u * M + d) := by omega
    have e2 : 2 * (u * M) + (2 * d + 1) = 2 * (u * M + d) + 1 := by omega
    rw [e1, e2, Nat.mul_succ]; omega

/-- a whole block u sums to (M − 1) n + M (1 + V u + Y u) -/
theorem lane_block (B M : Nat) (V Y : Nat → Nat) (u : Nat) (hM : 1 ≤ M) (hV : V u < B) :
    rangeSum (digitLaneSeq B M V Y) (2 * (u * M)) (2 * M) = (M - 1) * (2 * B * M) + M * (1 + V u + Y u) := by
  have e : 2 * M = 2 * (M - 1) + 2 := by omega
  rw [e, rangeSum_add, lane_within B M V Y u hV (M - 1) (Nat.le_refl _)]
  rw [rangeSum_two]
  have p := lane_pair_last B M V Y u hM
  have e3 : 2 * (u * M) + 2 * (M - 1) = 2 * (u * M + (M - 1)) := by omega
  rw [e3, Nat.mul_comm (2 * B * M) (M - 1)]; omega

/-- **Lemma 1 (blocks):** F at the start of block u is (M − 1) n u + M · F₁(u), F₁ the prefix sum of METH-43 -/
theorem lane_prefix_block (B M : Nat) (V Y : Nat → Nat) (hM : 1 ≤ M) (hV : ∀ u, u < B → V u < B) :
    ∀ u, u ≤ B → rangeSum (digitLaneSeq B M V Y) 0 (2 * (u * M)) =
      (M - 1) * (2 * B * M) * u + M * rangeSum (md V Y) 0 (2 * u)
  | 0, _ => by simp [rangeSum]
  | u + 1, hu => by
    have ih := lane_prefix_block B M V Y hM hV u (by omega)
    have e : 2 * ((u + 1) * M) = 2 * (u * M) + 2 * M := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e, rangeSum_add, Nat.zero_add, ih, lane_block B M V Y u hM (hV u (by omega))]
    rw [show 2 * (u + 1) = 2 * u + 2 by omega, md_pair]
    have h1 : M * (rangeSum (md V Y) 0 (2 * u) + (1 + V u + Y u)) =
        M * rangeSum (md V Y) 0 (2 * u) + M * (1 + V u + Y u) := Nat.mul_add _ _ _
    have h2 : (M - 1) * (2 * B * M) * (u + 1) = (M - 1) * (2 * B * M) * u + (M - 1) * (2 * B * M) :=
      Nat.mul_succ _ _
    rw [h1, h2]; omega

/-- **Lemma 1:** F(u, d) = (M − 1) n u + M F₁(u) + n d for u < B, d < M -/
theorem lane_prefix (B M : Nat) (V Y : Nat → Nat) (hM : 1 ≤ M) (hV : ∀ u, u < B → V u < B) (u d : Nat)
    (hu : u < B) (hd : d < M) :
    rangeSum (digitLaneSeq B M V Y) 0 (2 * (u * M + d)) =
      (M - 1) * (2 * B * M) * u + M * rangeSum (md V Y) 0 (2 * u) + 2 * B * M * d := by
  have e : 2 * (u * M + d) = 2 * (u * M) + 2 * d := by omega
  rw [e, rangeSum_add, Nat.zero_add, lane_prefix_block B M V Y hM hV u (by omega),
    lane_within B M V Y u (hV u hu) d (by omega)]


/-! ### A2. The base-3 pattern of `min_digit.py` -/

def pi3N : Nat → Nat | 0 => 2 | 1 => 0 | _ => 1
def e3N : Nat → Nat | 0 => 1 | _ => 2
/-- φ(c) = Σ_(c' < c) (π(c') + e(c') − 2): 0, 1, 1 -/
def phiN : Nat → Nat | 0 => 0 | _ => 1

theorem pat3_valid : ValidPattern 3 pi3N e3N := validPattern_of_check 3 pi3N e3N (by decide)

def Vt (K : Nat) : Nat → Nat := digitVal 3 K pi3N
def Yt (K : Nat) : Nat → Nat := yVal 3 K pi3N e3N
/-- digit b=3 Kp=K (`digit_lanes.py`): K upper levels and a lowest level of base M, n = 2·3^K·M -/
def laneSeq (K M : Nat) : Nat → Nat := digitLaneSeq (3 ^ K) M (Vt K) (Yt K)
def Phi (K : Nat) (u : Nat) : Nat := digitSum 3 phiN K u

theorem md_eq (K : Nat) : md (Vt K) (Yt K) = minDigitSeq 3 K pi3N e3N := by
  funext idx; simp [md, minDigitSeq, xVal, Vt, Yt]

theorem digitSum_congr (b : Nat) (hb : 0 < b) (W W' : Nat → Nat) (h : ∀ d, d < b → W d = W' d) :
    ∀ k j, digitSum b W k j = digitSum b W' k j
  | 0, _ => rfl
  | k + 1, j => by simp only [digitSum, digitSum_congr b hb W W' h k (j / b), h (j % b) (Nat.mod_lt _ hb)]

theorem Vt_lt (K u : Nat) (hu : u < 3 ^ K) : Vt K u < 3 ^ K := digitVal_lt 3 pi3N e3N pat3_valid K u hu

/-- F₁(u) = 2·3^K·u + Φ(u): the prefix sum of METH-43 in the form of `digit_recurrence.md` §1 -/
theorem F1_eq (K u : Nat) (hu : u < 3 ^ K) :
    rangeSum (md (Vt K) (Yt K)) 0 (2 * u) = 2 * 3 ^ K * u + Phi K u := by
  cases K with
  | zero =>
    have : u = 0 := by simp at hu; omega
    subst this; simp [rangeSum, Phi, digitSum]
  | succ K =>
    rw [md_eq, minDigit_prefix_F 3 pi3N e3N pat3_valid (K + 1) u hu]
    have hp : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by omega)
    have hp1 : 3 ^ (K + 1) = 3 ^ K * 3 := Nat.pow_succ 3 K
    have hw : ∀ d, d < 3 → wF 3 (K + 1) pi3N e3N d = phiN d + (2 * 3 ^ (K + 1)) * d := by
      intro d hd
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;>
        simp [wF, prefPE, sumTo, pi3N, e3N, phiN, hp1] <;> omega
    rw [digitSum_congr 3 (by omega) _ _ hw, digitSum_add_linear 3 (by omega) phiN (2 * 3 ^ (K + 1)) (K + 1) u hu]
    simp only [Phi]; omega

/-- **Lemma 1, base 3:** F(u, d) = M n u + M Φ(u) + n d with n = 2·3^K·M -/
theorem F_eq (K M u d : Nat) (hM : 1 ≤ M) (hu : u < 3 ^ K) (hd : d < M) :
    rangeSum (laneSeq K M) 0 (2 * (u * M + d)) =
      M * (2 * 3 ^ K * M) * u + M * Phi K u + 2 * 3 ^ K * M * d := by
  simp only [laneSeq]
  rw [lane_prefix (3 ^ K) M (Vt K) (Yt K) hM (fun u hu => Vt_lt K u hu) u d hu hd, F1_eq K u hu]
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm]
  omega

/-! ### B. The points of P_K are the digit pairs -/

open E34DigitRecurrence in
theorem mem_D3 (d : Int × Int) : d ∈ D3 ↔ ∃ c c' : Nat, c < 3 ∧ c' < 3 ∧ d = ((c : Int) - c', phi3 c - phi3 c' + pi3 c) := by
  simp only [D3, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c, hc, c', hc', rfl⟩; exact ⟨c, c', hc, hc', rfl⟩
  · rintro ⟨c, c', hc, hc', rfl⟩; exact ⟨c, hc, c', hc', rfl⟩

open E34DigitRecurrence in
theorem phi_pi_cast (c : Nat) (hc : c < 3) : (phiN c : Int) = phi3 c ∧ (pi3N c : Int) = pi3 c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> decide

theorem Phi_succ (K U : Nat) : Phi (K + 1) U = 3 * Phi K (U / 3) + phiN (U % 3) := rfl
theorem Vt_succ (K U : Nat) : Vt (K + 1) U = 3 * Vt K (U / 3) + pi3N (U % 3) := rfl

open E34DigitRecurrence in
/-- (L, A) ∈ P_K exactly when L = u − u′ and A = Φ(u) − Φ(u′) + V(u) for two block indices u, u′ < 3^K -/
theorem link : ∀ K (y1 y2 : Int), Pseq K y1 y2 = true ↔
    ∃ u u' : Nat, u < 3 ^ K ∧ u' < 3 ^ K ∧ y1 = (u : Int) - u' ∧ y2 = (Phi K u : Int) - Phi K u' + Vt K u
  | 0, y1, y2 => by
    simp only [Pseq, Bool.and_eq_true, decide_eq_true_eq, Nat.pow_zero]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨0, 0, by omega, by omega, by simp, by simp [Phi, Vt, digitSum, digitVal]⟩
    · rintro ⟨u, u', hu, hu', e1, e2⟩
      have h0 : u = 0 := by omega
      have h0' : u' = 0 := by omega
      subst h0 h0'
      simp [Phi, Vt, digitSum, digitVal] at e2
      exact ⟨by omega, e2⟩
  | K + 1, y1, y2 => by
    have hP : Pseq (K + 1) y1 y2 = step (Pseq K) y1 y2 := rfl
    rw [hP, step_iff]
    have hpow : 3 ^ (K + 1) = 3 * 3 ^ K := by rw [Nat.pow_succ]; omega
    constructor
    · rintro ⟨d, hd, x1, x2, hx, e1, e2⟩
      obtain ⟨c, c', hc, hc', rfl⟩ := (mem_D3 d).1 hd
      obtain ⟨u, u', hu, hu', f1, f2⟩ := (link K x1 x2).1 hx
      obtain ⟨hφ, hπ⟩ := phi_pi_cast c hc
      obtain ⟨hφ', -⟩ := phi_pi_cast c' hc'
      refine ⟨3 * u + c, 3 * u' + c', by omega, by omega, by simp only at e1; omega, ?_⟩
      have q1 : (3 * u + c) / 3 = u := by omega
      have r1 : (3 * u + c) % 3 = c := by omega
      have q2 : (3 * u' + c') / 3 = u' := by omega
      have r2 : (3 * u' + c') % 3 = c' := by omega
      rw [Phi_succ, Phi_succ, Vt_succ, q1, r1, q2, r2]
      simp only at e2
      omega
    · rintro ⟨U, U', hU, hU', e1, e2⟩
      refine ⟨((U % 3 : Nat) - (U' % 3 : Nat), phi3 (U % 3) - phi3 (U' % 3) + pi3 (U % 3)),
        (mem_D3 _).2 ⟨U % 3, U' % 3, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), rfl⟩,
        (U / 3 : Nat) - (U' / 3 : Nat), (Phi K (U / 3) : Int) - Phi K (U' / 3) + Vt K (U / 3),
        (link K _ _).2 ⟨U / 3, U' / 3, by omega, by omega, rfl, rfl⟩, ?_, ?_⟩
      · simp only; omega
      · rw [Phi_succ, Phi_succ, Vt_succ] at e2
        obtain ⟨hφ, hπ⟩ := phi_pi_cast (U % 3) (Nat.mod_lt _ (by omega))
        obtain ⟨hφ', -⟩ := phi_pi_cast (U' % 3) (Nat.mod_lt _ (by omega))
        simp only
        omega

open E34DigitRecurrence in
theorem dfacts (c c' : Nat) (hc : c < 3) (hc' : c' < 3) :
    0 ≤ phi3 c - phi3 c' + pi3 c ∧ phi3 c - phi3 c' + pi3 c ≤ 2 ∧
    (phi3 c - phi3 c' + pi3 c = 2 → 0 ≤ (c : Int) - c') := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
  rcases (by omega : c' = 0 ∨ c' = 1 ∨ c' = 2) with rfl | rfl | rfl <;> decide

open E34DigitRecurrence in
/-- the points of P_K have 0 ≤ A ≤ 3^K − 1, and L ≥ 0 when A = 3^K − 1 -/
theorem P_bounds : ∀ K (y1 y2 : Int), Pseq K y1 y2 = true →
    0 ≤ y2 ∧ y2 + 1 ≤ (3 : Int) ^ K ∧ (y2 + 1 = (3 : Int) ^ K → 0 ≤ y1)
  | 0, y1, y2, h => by
    simp only [Pseq, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Int.pow_zero]; omega
  | K + 1, y1, y2, h => by
    have hP : Pseq (K + 1) y1 y2 = step (Pseq K) y1 y2 := rfl
    rw [hP, step_iff] at h
    obtain ⟨d, hd, x1, x2, hx, e1, e2⟩ := h
    obtain ⟨c, c', hc, hc', rfl⟩ := (mem_D3 d).1 hd
    obtain ⟨b0, b1, b2⟩ := P_bounds K x1 x2 hx
    obtain ⟨f0, f1, f2⟩ := dfacts c c' hc hc'
    have hp : (3 : Int) ^ (K + 1) = 3 * 3 ^ K := by rw [Int.pow_succ]; omega
    simp only at e1 e2
    rw [hp]
    refine ⟨by omega, by omega, fun h3 => ?_⟩
    have hx2 : x2 + 1 = 3 ^ K := by omega
    have g1 := b2 hx2
    have hd2 : phi3 c - phi3 c' + pi3 c = 2 := by omega
    have g2 := f2 hd2
    omega

/-! ### C. The runs from an x to an x and from a y to a y -/

/-- the value M(nL + A) + n(d − d') + d + 1, n = 2·3^K·M -/
def val (K M : Nat) (L A : Int) (d d' : Nat) : Int :=
  (M : Int) * (2 * (3 : Int) ^ K * M * L + A) + 2 * (3 : Int) ^ K * M * ((d : Int) - d') + d + 1

theorem val_repr (K M : Nat) (L A : Int) (d d' : Nat) :
    val K M L A d d' = (M : Int) * (2 * (3 : Int) ^ K * ((M : Int) * L + ((d : Int) - d')) + A) + ((d : Int) + 1) := by
  unfold val
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem repr_unique (m q1 q2 s1 s2 : Int) (hm : 0 < m) (h1 : 0 ≤ s1 ∧ s1 < m) (h2 : 0 ≤ s2 ∧ s2 < m)
    (h : m * q1 + s1 = m * q2 + s2) : q1 = q2 ∧ s1 = s2 := by
  have a1 := (Int.ediv_emod_unique (a := m * q1 + s1) (b := m) (r := s1) (q := q1) hm).2 ⟨by omega, h1.1, h1.2⟩
  have a2 := (Int.ediv_emod_unique (a := m * q1 + s1) (b := m) (r := s2) (q := q2) hm).2 ⟨by omega, h2.1, h2.2⟩
  exact ⟨by omega, by omega⟩

/-- the representation V = M(2B·N + A) + r is unique, with the sign handled: |V₁| = |V₂| forces (N, A, r) equal -/
theorem inj_core (B M N1 N2 A1 A2 r1 r2 : Int) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hA1 : 0 ≤ A1 ∧ A1 ≤ B - 1) (hA2 : 0 ≤ A2 ∧ A2 ≤ B - 1) (hr1 : 1 ≤ r1 ∧ r1 ≤ M) (hr2 : 1 ≤ r2 ∧ r2 ≤ M)
    (hc1 : A1 = B - 1 → r1 = M → 0 ≤ N1) (hc2 : A2 = B - 1 → r2 = M → 0 ≤ N2)
    (h : (M * (2 * B * N1 + A1) + r1).natAbs = (M * (2 * B * N2 + A2) + r2).natAbs) :
    N1 = N2 ∧ A1 = A2 ∧ r1 = r2 := by
  rcases Int.natAbs_eq_natAbs_iff.1 h with h | h
  · obtain ⟨hq, hr⟩ := repr_unique M (2 * B * N1 + A1) (2 * B * N2 + A2) (r1 - 1) (r2 - 1) (by omega)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    have e : (2 * B) * N1 + A1 = (2 * B) * N2 + A2 := hq
    obtain ⟨hN, hA⟩ := repr_unique (2 * B) N1 N2 A1 A2 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
    exact ⟨hN, hA, by omega⟩
  · exfalso
    generalize hq1 : 2 * B * N1 + A1 = q1 at h
    generalize hq2 : 2 * B * N2 + A2 = q2 at h
    have hs : M * (q1 + q2) = -(r1 + r2) := by rw [Int.mul_add]; omega
    have hq : q1 + q2 = -1 ∨ q1 + q2 = -2 := by
      rcases (by omega : 0 ≤ q1 + q2 ∨ q1 + q2 ≤ -3 ∨ q1 + q2 = -1 ∨ q1 + q2 = -2) with g | g | g | g
      · have := Int.mul_nonneg (by omega : (0 : Int) ≤ M) g; omega
      · have := Int.mul_le_mul_of_nonneg_left g (by omega : (0 : Int) ≤ M); omega
      · exact Or.inl g
      · exact Or.inr g
    have hsum : 2 * B * (N1 + N2) = q1 + q2 - A1 - A2 := by rw [Int.mul_add]; omega
    have hN : N1 + N2 = -1 := by
      rcases (by omega : 0 ≤ N1 + N2 ∨ N1 + N2 ≤ -2 ∨ N1 + N2 = -1) with g | g | g
      · have := Int.mul_nonneg (by omega : (0 : Int) ≤ 2 * B) g; omega
      · have := Int.mul_le_mul_of_nonneg_left g (by omega : (0 : Int) ≤ 2 * B); omega
      · exact g
    rw [hN] at hsum
    have hA : A1 = B - 1 ∧ A2 = B - 1 ∧ q1 + q2 = -2 := by omega
    have hr : r1 = M ∧ r2 = M := by
      rw [hA.2.2] at hs; omega
    have g1 := hc1 hA.1 hr.1
    have g2 := hc2 hA.2.1 hr.2
    omega

theorem rangeSum_succ0 (π : Nat → Nat) (t : Nat) : rangeSum π 0 (t + 1) = rangeSum π 0 t + π t := by
  simp [rangeSum]

theorem G_eq (K M u d : Nat) (hM : 1 ≤ M) (hu : u < 3 ^ K) (hd : d < M) :
    rangeSum (laneSeq K M) 0 (2 * (u * M + d) + 1) =
      M * (2 * 3 ^ K * M) * u + M * Phi K u + 2 * 3 ^ K * M * d + (M * Vt K u + d + 1) := by
  rw [rangeSum_succ0, F_eq K M u d hM hu hd]
  simp only [laneSeq]
  rw [lane_even _ _ _ _ _ _ hd]

theorem pair_lt (K M u d : Nat) (hu : u < 3 ^ K) (hd : d < M) : u * M + d < 3 ^ K * M := by
  have := Nat.mul_le_mul_right M (show u + 1 ≤ 3 ^ K by omega)
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem mem_seg (n : Nat) (π : Nat → Nat) (u d : Nat) (h : u + d < n) : segSum π u (u + d) ∈ allConsecSums n π := by
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨u, by omega, d, by omega, rfl⟩

/-- the run from x_i to x_j (i ≤ j) has the value `val`; the run from y_j to y_(i−1) (j < i) has −`val` -/
theorem run_val (K M u u' d d' : Nat) (hM : 1 ≤ M) (hu : u < 3 ^ K) (hu' : u' < 3 ^ K) (hd : d < M) (hd' : d' < M) :
    (u' * M + d' ≤ u * M + d →
      (segSum (laneSeq K M) (2 * (u' * M + d')) (2 * (u * M + d)) : Int) =
        val K M ((u : Int) - u') ((Phi K u : Int) - Phi K u' + Vt K u) d d') ∧
    (u * M + d < u' * M + d' →
      (segSum (laneSeq K M) (2 * (u * M + d) + 1) (2 * (u' * M + d') - 1) : Int) =
        - val K M ((u : Int) - u') ((Phi K u : Int) - Phi K u' + Vt K u) d d') := by
  have hF := F_eq K M u' d' hM hu' hd'
  have hG := G_eq K M u d hM hu hd
  constructor
  · intro hij
    have hs := seg_eq (laneSeq K M) (2 * (u' * M + d')) (2 * (u * M + d) - 2 * (u' * M + d'))
    have e1 : 2 * (u' * M + d') + (2 * (u * M + d) - 2 * (u' * M + d') + 1) = 2 * (u * M + d) + 1 := by omega
    have e2 : 2 * (u' * M + d') + (2 * (u * M + d) - 2 * (u' * M + d')) = 2 * (u * M + d) := by omega
    rw [e1, e2, hG, hF] at hs
    have hI := congrArg (fun x : Nat => (x : Int)) hs
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] at hI
    unfold val
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_comm, Int.mul_left_comm] at hI ⊢
    omega
  · intro hij
    have hG' := G_eq K M u d hM hu hd
    have hs := seg_eq (laneSeq K M) (2 * (u * M + d) + 1) (2 * (u' * M + d') - 2 * (u * M + d) - 2)
    have e1 : 2 * (u * M + d) + 1 + (2 * (u' * M + d') - 2 * (u * M + d) - 2 + 1) = 2 * (u' * M + d') := by omega
    have e2 : 2 * (u * M + d) + 1 + (2 * (u' * M + d') - 2 * (u * M + d) - 2) = 2 * (u' * M + d') - 1 := by omega
    rw [e1, e2, hG', hF] at hs
    have hI := congrArg (fun x : Nat => (x : Int)) hs
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] at hI
    unfold val
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_comm, Int.mul_left_comm,
      Int.neg_add] at hI ⊢
    omega

open E34DigitRecurrence in
/-- every value of a point of P_K is a run sum of the lane design -/
theorem val_mem (K M : Nat) (hM : 1 ≤ M) (L A : Int) (d d' : Nat) (hP : Pseq K L A = true) (hd : d < M) (hd' : d' < M) :
    (val K M L A d d').natAbs ∈ allConsecSums (2 * 3 ^ K * M) (laneSeq K M) := by
  obtain ⟨u, u', hu, hu', rfl, rfl⟩ := (link K L A).1 hP
  obtain ⟨ha, hb⟩ := run_val K M u u' d d' hM hu hu' hd hd'
  have lj := pair_lt K M u d hu hd
  have li := pair_lt K M u' d' hu' hd'
  have hn : 2 * 3 ^ K * M = 2 * (3 ^ K * M) := Nat.mul_assoc _ _ _
  by_cases hij : u' * M + d' ≤ u * M + d
  · have e := ha hij
    have hv : (val K M ((u : Int) - u') ((Phi K u : Int) - Phi K u' + Vt K u) d d').natAbs =
        segSum (laneSeq K M) (2 * (u' * M + d')) (2 * (u * M + d)) := by omega
    rw [hv]
    have e3 : 2 * (u * M + d) = 2 * (u' * M + d') + (2 * (u * M + d) - 2 * (u' * M + d')) := by omega
    rw [e3]; exact mem_seg _ _ _ _ (by omega)
  · have e := hb (by omega)
    have hv : (val K M ((u : Int) - u') ((Phi K u : Int) - Phi K u' + Vt K u) d d').natAbs =
        segSum (laneSeq K M) (2 * (u * M + d) + 1) (2 * (u' * M + d') - 1) := by omega
    rw [hv]
    have e3 : 2 * (u' * M + d') - 1 = 2 * (u * M + d) + 1 + (2 * (u' * M + d') - 1 - (2 * (u * M + d) + 1)) := by omega
    rw [e3]; exact mem_seg _ _ _ _ (by omega)

open E34DigitRecurrence in
/-- distinct (point, d, d′) give distinct values -/
theorem val_inj (K M : Nat) (hM : 1 ≤ M) (L1 A1 L2 A2 : Int) (d1 d1' d2 d2' : Nat)
    (h1 : Pseq K L1 A1 = true) (h2 : Pseq K L2 A2 = true) (hd1 : d1 < M) (hd1' : d1' < M) (hd2 : d2 < M) (hd2' : d2' < M)
    (h : (val K M L1 A1 d1 d1').natAbs = (val K M L2 A2 d2 d2').natAbs) :
    L1 = L2 ∧ A1 = A2 ∧ d1 = d2 ∧ d1' = d2' := by
  rw [val_repr, val_repr] at h
  obtain ⟨a0, a1, a2⟩ := P_bounds K L1 A1 h1
  obtain ⟨b0, b1, b2⟩ := P_bounds K L2 A2 h2
  have hB : (1 : Int) ≤ 3 ^ K := by
    have h := Nat.one_le_pow K 3 (by omega)
    have e : ((3 ^ K : Nat) : Int) = (3 : Int) ^ K := by simp
    omega
  have corner : ∀ (L A : Int) (dd dd' : Nat), dd' < M → (A + 1 = 3 ^ K → 0 ≤ L) →
      A = 3 ^ K - 1 → (dd : Int) + 1 = M → 0 ≤ (M : Int) * L + ((dd : Int) - dd') := by
    intro L A dd dd' hdd' hc hA hr
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ M) (hc (by omega)); omega
  obtain ⟨hN, hA, hr⟩ := inj_core (3 ^ K) M _ _ A1 A2 ((d1 : Int) + 1) ((d2 : Int) + 1) hB (by omega)
    ⟨a0, by omega⟩ ⟨b0, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (corner L1 A1 d1 d1' hd1' a2) (corner L2 A2 d2 d2' hd2' b2) h
  have hd : d1 = d2 := by omega
  subst hd
  have e : (M : Int) * (L1 - 1) + ((M : Int) - 1 - d1') = (M : Int) * (L2 - 1) + ((M : Int) - 1 - d2') := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
  obtain ⟨hL, hd'⟩ := repr_unique M (L1 - 1) (L2 - 1) ((M : Int) - 1 - d1') ((M : Int) - 1 - d2') (by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
  exact ⟨by omega, hA, rfl, by omega⟩

/-! ### C4. The lower bound: a_K M² distinct run sums -/

open E34DigitRecurrence

theorem sumR_eq_list (f : Int → Nat) (lo : Int) : ∀ w, sumR f lo w = ((List.range w).map (fun (i : Nat) => f (lo + (i : Int)))).sum
  | 0 => rfl
  | w + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ← sumR_eq_list f lo w]
    simp [sumR]

theorem sum_map_mul (l : List Nat) (g : Nat → Nat) (c : Nat) : (l.map (fun i => g i * c)).sum = (l.map g).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem sum_const (l : List Nat) (c : Nat) : (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem nodup_flatMap_of {α β : Type} (l : List α) (f : α → List β) (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hd : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, ∀ y ∈ f b, x ≠ y) : (l.flatMap f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun a ha => List.nodup_iff_pairwise_ne.mp (hf a ha), ?_⟩
  exact (List.nodup_iff_pairwise_ne.mp hl).imp_of_mem (fun ha hb hab => hd _ ha _ hb hab)

/-- the block of a box point (i, j): its M² digit pairs (d, d′), if (lo + i, lo + j) ∈ P_K -/
def blk (K M i j : Nat) : List (Nat × Nat × Nat × Nat) :=
  if Pseq K (lo K + i) (lo K + j) then (List.range M).flatMap (fun d => (List.range M).map (fun d' => (i, j, d, d'))) else []

def idxL (K M : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (wd K)).flatMap (fun i => (List.range (wd K)).flatMap (fun j => blk K M i j))

theorem mem_blk (K M i j : Nat) (t : Nat × Nat × Nat × Nat) :
    t ∈ blk K M i j ↔ t.1 = i ∧ t.2.1 = j ∧ Pseq K (lo K + i) (lo K + j) = true ∧ t.2.2.1 < M ∧ t.2.2.2 < M := by
  unfold blk
  split
  · rename_i hP
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨d, hd, d', hd', rfl⟩; exact ⟨rfl, rfl, hP, hd, hd'⟩
    · rintro ⟨h1, h2, -, h3, h4⟩
      exact ⟨t.2.2.1, h3, t.2.2.2, h4, by rcases t with ⟨a, b, c, e⟩; simp_all⟩
  · rename_i hP
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨-, -, h, -⟩; exact hP h

theorem mem_idxL (K M : Nat) (t : Nat × Nat × Nat × Nat) :
    t ∈ idxL K M ↔ t.1 < wd K ∧ t.2.1 < wd K ∧ Pseq K (lo K + t.1) (lo K + t.2.1) = true ∧ t.2.2.1 < M ∧ t.2.2.2 < M := by
  simp only [idxL, List.mem_flatMap, List.mem_range, mem_blk]
  constructor
  · rintro ⟨i, hi, j, hj, h1, h2, h3, h4, h5⟩; subst h1 h2; exact ⟨hi, hj, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨t.1, h1, t.2.1, h2, rfl, rfl, h3, h4, h5⟩

theorem blk_nodup (K M i j : Nat) : (blk K M i j).Nodup := by
  unfold blk
  split
  · apply nodup_flatMap_of _ _ List.nodup_range
    · intro d _
      exact nodup_map_on_gen _ List.nodup_range (fun a b _ _ h => by simp only [Prod.mk.injEq] at h; exact h.2.2.2)
    · intro a _ b _ hab x hx y hy hxy
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
      simp only [Prod.mk.injEq] at hxy; exact hab hxy.2.2.1
  · exact List.nodup_nil

theorem idxL_nodup (K M : Nat) : (idxL K M).Nodup := by
  apply nodup_flatMap_of _ _ List.nodup_range
  · intro i _
    apply nodup_flatMap_of _ _ List.nodup_range
    · intro j _; exact blk_nodup K M i j
    · intro a _ b _ hab x hx y hy hxy
      rw [mem_blk] at hx hy; rw [← hxy] at hy; exact hab (hx.2.1.symm.trans hy.2.1)
  · intro a _ b _ hab x hx y hy hxy
    simp only [List.mem_flatMap, List.mem_range, mem_blk] at hx hy
    obtain ⟨_, _, h1, -⟩ := hx; obtain ⟨_, _, h2, -⟩ := hy
    rw [← hxy] at h2; exact hab (h1.symm.trans h2)

theorem blk_length (K M i j : Nat) :
    (blk K M i j).length = (if Pseq K (lo K + i) (lo K + j) then 1 else 0) * (M * M) := by
  unfold blk
  split
  · simp only [List.length_flatMap, List.length_map, List.length_range, sum_const, Nat.one_mul]
  · simp

theorem idxL_length (K M : Nat) : (idxL K M).length = a K * (M * M) := by
  simp only [idxL, List.length_flatMap, blk_length, a, cnt]
  rw [sumR_eq_list]
  simp only [sumR_eq_list, sum_map_mul]

/-- the value list: |val| of every (point of P_K, d, d′) -/
def valAt (K M : Nat) (t : Nat × Nat × Nat × Nat) : Nat :=
  (val K M (lo K + t.1) (lo K + t.2.1) t.2.2.1 t.2.2.2).natAbs

/-- **Theorem 1, lower bound** (`MIN-DESIGN`): the runs from an x to an x and from a y to a y alone give a_K M² distinct sums -/
theorem lane_lower (K M : Nat) (hM : 1 ≤ M) :
    a K * (M * M) ≤ distinctSumCount (2 * 3 ^ K * M) (laneSeq K M) := by
  unfold distinctSumCount
  have hnd : ((idxL K M).map (valAt K M)).Nodup := by
    apply nodup_map_on_gen _ (idxL_nodup K M)
    intro t1 t2 h1 h2 h
    rw [mem_idxL] at h1 h2
    obtain ⟨hL, hA, hd, hd'⟩ := val_inj K M hM _ _ _ _ _ _ _ _ h1.2.2.1 h2.2.2.1 h1.2.2.2.1 h1.2.2.2.2
      h2.2.2.2.1 h2.2.2.2.2 h
    rcases t1 with ⟨i1, j1, a1, b1⟩; rcases t2 with ⟨i2, j2, a2, b2⟩
    simp only at hL hA hd hd' ⊢
    have : i1 = i2 := by omega
    have : j1 = j2 := by omega
    subst_vars; rfl
  have hsub : ∀ x ∈ (idxL K M).map (valAt K M), x ∈ (allConsecSums (2 * 3 ^ K * M) (laneSeq K M)).eraseDups := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    rw [mem_idxL] at ht
    exact List.mem_eraseDups.2 (val_mem K M hM _ _ _ _ ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2)
  have := length_le_of_nodup_subset hnd hsub
  rw [List.length_map, idxL_length] at this
  exact this

/-! ### D. The upper bound: every run sum is in a list of length a_K M² + 2·9^K(2M − 1) + n -/

/-- F(u, d) − F(u′, d′) with κ = d − d′ + M − 1 -/
def ffv (K M u u' κ : Nat) : Int :=
  (M : Int) * (2 * (3 : Int) ^ K * M) * ((u : Int) - u') + M * ((Phi K u : Int) - Phi K u')
    + 2 * (3 : Int) ^ K * M * ((κ : Int) - ((M : Int) - 1))

/-- G(u, d) − G(u′, d′) with κ = d − d′ + M − 1 -/
def ggv (K M u u' κ : Nat) : Int :=
  ffv K M u u' κ + M * ((Vt K u : Int) - Vt K u') + ((κ : Int) - ((M : Int) - 1))

def tab (K M : Nat) (g : Nat → Nat → Nat → Int) : List Int :=
  (List.range (3 ^ K)).flatMap (fun u => (List.range (3 ^ K)).flatMap (fun u' => (List.range (2 * M - 1)).map (g u u')))

def cover (K M : Nat) : List Int :=
  ((idxL K M).map (valAt K M)).map (fun x : Nat => (x : Int)) ++ tab K M (ffv K M) ++ tab K M (ggv K M)
    ++ (List.range (2 * 3 ^ K * M)).map
        (fun p => (rangeSum (laneSeq K M) 0 (2 * 3 ^ K * M) : Int) - rangeSum (laneSeq K M) 0 p)

theorem tab_length (K M : Nat) (g : Nat → Nat → Nat → Int) : (tab K M g).length = 3 ^ K * (3 ^ K * (2 * M - 1)) := by
  simp only [tab, List.length_flatMap, List.length_map, List.length_range, sum_const]

theorem mem_tab (K M : Nat) (g : Nat → Nat → Nat → Int) (u u' κ : Nat) (hu : u < 3 ^ K) (hu' : u' < 3 ^ K)
    (hκ : κ < 2 * M - 1) : g u u' κ ∈ tab K M g := by
  simp only [tab, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨u, hu, u', hu', κ, hκ, rfl⟩

theorem pair_decomp (K M j : Nat) (hM : 1 ≤ M) (hj : j < 3 ^ K * M) : ∃ u d, u < 3 ^ K ∧ d < M ∧ j = u * M + d := by
  refine ⟨j / M, j % M, (Nat.div_lt_iff_lt_mul (by omega)).2 hj, Nat.mod_lt _ (by omega), ?_⟩
  have := Nat.div_add_mod j M
  rw [Nat.mul_comm] at this; omega

/-- a point of P_K from two block indices, located in the box: its tuple is in `idxL` -/
theorem low_mem (K M : Nat) (u u' d d' : Nat) (hu : u < 3 ^ K) (hu' : u' < 3 ^ K) (hd : d < M) (hd' : d' < M) :
    ((val K M ((u : Int) - u') ((Phi K u : Int) - Phi K u' + Vt K u) d d').natAbs : Int) ∈ cover K M := by
  have hP := (link K ((u : Int) - u') ((Phi K u : Int) - Phi K u' + Vt K u)).2 ⟨u, u', hu, hu', rfl, rfl⟩
  have hS := supp_seq K _ _ hP
  have hlo := lo K
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  refine List.mem_map.2 ⟨_, List.mem_map.2 ⟨(((u : Int) - u' - lo K).toNat, ((Phi K u : Int) - Phi K u' + Vt K u - lo K).toNat, d, d'),
    (mem_idxL K M _).2 ⟨by simp only; omega, by simp only; omega, ?_, hd, hd'⟩, rfl⟩, ?_⟩
  · simp only
    rw [show lo K + ((u : Int) - u' - lo K).toNat = (u : Int) - u' by omega,
      show lo K + ((Phi K u : Int) - Phi K u' + Vt K u - lo K).toNat = (Phi K u : Int) - Phi K u' + Vt K u by omega]
    exact hP
  · simp only [valAt]
    rw [show lo K + ((u : Int) - u' - lo K).toNat = (u : Int) - u' by omega,
      show lo K + ((Phi K u : Int) - Phi K u' + Vt K u - lo K).toNat = (Phi K u : Int) - Phi K u' + Vt K u by omega]

/-- every run sum of the lane design is in `cover` -/
theorem run_cover (K M : Nat) (hM : 1 ≤ M) (s : Nat) (hs : s ∈ allConsecSums (2 * 3 ^ K * M) (laneSeq K M)) :
    (s : Int) ∈ cover K M := by
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range] at hs
  obtain ⟨p, hp, δ, hδ, rfl⟩ := hs
  have hseg := seg_eq (laneSeq K M) p δ
  have hn : 2 * 3 ^ K * M = 2 * (3 ^ K * M) := Nat.mul_assoc _ _ _
  by_cases hq : p + (δ + 1) = 2 * 3 ^ K * M
  · rw [hq] at hseg
    exact List.mem_append_right _ (List.mem_map.2 ⟨p, List.mem_range.2 hp, by omega⟩)
  · obtain ⟨u, d, hu, hd, hj⟩ := pair_decomp K M ((p + δ + 1) / 2) hM (by omega)
    obtain ⟨u', d', hu', hd', hi⟩ := pair_decomp K M (p / 2) hM (by omega)
    have cast_sub : ((d + (M - 1 - d') : Nat) : Int) = (d : Int) + ((M : Int) - 1 - d') := by omega
    rcases Nat.mod_two_eq_zero_or_one p with hpe | hpo <;>
      rcases Nat.mod_two_eq_zero_or_one (p + δ + 1) with hqe | hqo
    · -- from an F to an F
      have hFq : rangeSum (laneSeq K M) 0 (p + (δ + 1)) = M * (2 * 3 ^ K * M) * u + M * Phi K u + 2 * 3 ^ K * M * d := by
        rw [show p + (δ + 1) = 2 * (u * M + d) by omega]; exact F_eq K M u d hM hu hd
      have hFp : rangeSum (laneSeq K M) 0 p = M * (2 * 3 ^ K * M) * u' + M * Phi K u' + 2 * 3 ^ K * M * d' := by
        rw [show p = 2 * (u' * M + d') by omega]; exact F_eq K M u' d' hM hu' hd'
      rw [hFq, hFp] at hseg
      have hI := congrArg (fun x : Nat => (x : Int)) hseg
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] at hI
      have hv : (segSum (laneSeq K M) p (p + δ) : Int) = ffv K M u u' (d + (M - 1 - d')) := by
        unfold ffv; rw [cast_sub]
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm, Int.mul_left_comm] at hI ⊢
        omega
      rw [hv]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (mem_tab K M _ u u' _ hu hu' (by omega))))
    · -- from an x to an x
      have h2 : p + δ = 2 * (u * M + d) := by omega
      have h1 : p = 2 * (u' * M + d') := by omega
      have e := (run_val K M u u' d d' hM hu hu' hd hd').1 (by omega)
      rw [h2, h1, e]
      have hnn : 0 ≤ val K M ((u : Int) - u') ((Phi K u : Int) - Phi K u' + Vt K u) d d' := by rw [← e]; omega
      rw [← Int.natAbs_of_nonneg hnn]
      exact low_mem K M u u' d d' hu hu' hd hd'
    · -- from a y to a y
      have h2 : p + δ = 2 * (u * M + d) - 1 := by omega
      have h1 : p = 2 * (u' * M + d') + 1 := by omega
      have e := (run_val K M u' u d' d hM hu' hu hd' hd).2 (by omega)
      rw [h2, h1, e]
      have hnn : 0 ≤ -val K M ((u' : Int) - u) ((Phi K u' : Int) - Phi K u + Vt K u') d' d := by rw [← e]; omega
      rw [← Int.natAbs_of_nonneg hnn, Int.natAbs_neg]
      exact low_mem K M u' u d' d hu' hu hd' hd
    · -- from a G to a G
      have hFq : rangeSum (laneSeq K M) 0 (p + (δ + 1)) =
          M * (2 * 3 ^ K * M) * u + M * Phi K u + 2 * 3 ^ K * M * d + (M * Vt K u + d + 1) := by
        rw [show p + (δ + 1) = 2 * (u * M + d) + 1 by omega]; exact G_eq K M u d hM hu hd
      have hFp : rangeSum (laneSeq K M) 0 p =
          M * (2 * 3 ^ K * M) * u' + M * Phi K u' + 2 * 3 ^ K * M * d' + (M * Vt K u' + d' + 1) := by
        rw [show p = 2 * (u' * M + d') + 1 by omega]; exact G_eq K M u' d' hM hu' hd'
      rw [hFq, hFp] at hseg
      have hI := congrArg (fun x : Nat => (x : Int)) hseg
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] at hI
      have hv : (segSum (laneSeq K M) p (p + δ) : Int) = ggv K M u u' (d + (M - 1 - d')) := by
        unfold ggv ffv; rw [cast_sub]
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm, Int.mul_left_comm] at hI ⊢
        omega
      rw [hv]
      exact List.mem_append_left _ (List.mem_append_right _ (mem_tab K M _ u u' _ hu hu' (by omega)))

/-- **Theorem 1, upper bound** (`MIN-DESIGN`): S ≤ a_K M² + 2·9^K(2M − 1) + n -/
theorem lane_upper (K M : Nat) (hM : 1 ≤ M) :
    distinctSumCount (2 * 3 ^ K * M) (laneSeq K M) ≤
      a K * (M * M) + 2 * (3 ^ K * (3 ^ K * (2 * M - 1))) + 2 * 3 ^ K * M := by
  unfold distinctSumCount
  have hnd : ((allConsecSums (2 * 3 ^ K * M) (laneSeq K M)).eraseDups.map (fun x : Nat => (x : Int))).Nodup :=
    nodup_map_on_gen _ (nodup_eraseDups _) (fun a b _ _ h => by omega)
  have hsub : ∀ y ∈ (allConsecSums (2 * 3 ^ K * M) (laneSeq K M)).eraseDups.map (fun x : Nat => (x : Int)),
      y ∈ cover K M := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact run_cover K M hM s (List.mem_eraseDups.1 hs)
  have := length_le_of_nodup_subset hnd hsub
  simp only [List.length_map, cover, List.length_append, idxL_length, tab_length, List.length_range] at this
  omega

/-- **Theorem 1** (`synthesis/digit_recurrence.md`), `MIN-DESIGN`: for digit b=3 Kp=K with lowest base M,
    a_K M² ≤ S ≤ a_K M² + 2·9^K(2M − 1) + 2·3^K·M, with n = 2·3^K·M.  So S/n² → a_K / (4·9^K) as M → ∞. -/
theorem lane_constant (K M : Nat) (hM : 1 ≤ M) :
    a K * (M * M) ≤ distinctSumCount (2 * 3 ^ K * M) (laneSeq K M) ∧
    distinctSumCount (2 * 3 ^ K * M) (laneSeq K M) ≤
      a K * (M * M) + 2 * (3 ^ K * (3 ^ K * (2 * M - 1))) + 2 * 3 ^ K * M :=
  ⟨lane_lower K M hM, lane_upper K M hM⟩

/-- **Theorem 1, as the constant** (`MIN-DESIGN`): with n = 2·3^K·M, a_K n² ≤ 4·9^K S ≤ a_K n² + 2·3^K (4·9^K + 2·3^K) n.
    So S/n² = a_K/(4·9^K) + O(1/n) for every K: c_K = a_K/(4·9^K) (with `a_rec`, a_(K+2) = 9a_(K+1) − 12a_K). -/
theorem lane_constant_n (K M : Nat) (hM : 1 ≤ M) :
    a K * ((2 * 3 ^ K * M) * (2 * 3 ^ K * M)) ≤ 4 * (3 ^ K * 3 ^ K) * distinctSumCount (2 * 3 ^ K * M) (laneSeq K M) ∧
    4 * (3 ^ K * 3 ^ K) * distinctSumCount (2 * 3 ^ K * M) (laneSeq K M) ≤
      a K * ((2 * 3 ^ K * M) * (2 * 3 ^ K * M)) + 2 * 3 ^ K * (4 * (3 ^ K * 3 ^ K) + 2 * 3 ^ K) * (2 * 3 ^ K * M) := by
  obtain ⟨h1, h2⟩ := lane_constant K M hM
  generalize distinctSumCount (2 * 3 ^ K * M) (laneSeq K M) = S at h1 h2 ⊢
  generalize a K = A at h1 h2 ⊢
  generalize 3 ^ K = B at h1 h2 ⊢
  have e1 : A * ((2 * B * M) * (2 * B * M)) = 4 * (B * B) * (A * (M * M)) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hle : 2 * (B * (B * (2 * M - 1))) + 2 * B * M ≤ 4 * (B * B) * M + 2 * B * M := by
    have : B * (B * (2 * M - 1)) ≤ B * (B * (2 * M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have e : 2 * (B * (B * (2 * M))) = 4 * (B * B) * M := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  have e2 : 4 * (B * B) * (4 * (B * B) * M + 2 * B * M) = 2 * B * (4 * (B * B) + 2 * B) * (2 * B * M) := by
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  constructor
  · rw [e1]; exact Nat.mul_le_mul_left _ h1
  · rw [e1, ← e2]
    have h3 : S ≤ A * (M * M) + (4 * (B * B) * M + 2 * B * M) := by omega
    have := Nat.mul_le_mul_left (4 * (B * B)) h3
    rwa [Nat.mul_add (4 * (B * B)) (A * (M * M))] at this

/-! ### E. The minimum side (`MIN-ALL`): the design is a permutation, so it bounds g(n) -/

/-- `laneSeq K M` is a permutation of 1…2·3^K·M for M ≥ 2 (CNT-18's `digitLane_isPerm`, with the tables valid by
    `digitVal_*` and `yVal_*` of `DigitAdditiveDefect.lean`) -/
theorem lane_isPerm (K M : Nat) (hM : 2 ≤ M) : IsPerm (2 * 3 ^ K * M) (laneSeq K M) := by
  unfold laneSeq
  apply digitLane_isPerm (3 ^ K) M (Nat.one_le_pow K 3 (by omega)) hM
  exact ⟨fun u hu => digitVal_lt 3 pi3N e3N pat3_valid K u hu,
    fun u1 u2 h1 h2 h => digitVal_inj 3 pi3N e3N pat3_valid K u1 u2 h1 h2 h,
    fun v hv => digitVal_surj 3 pi3N e3N pat3_valid K v hv,
    fun u hu => yVal_bounds 3 pi3N e3N pat3_valid K u hu,
    fun u1 u2 h1 h2 h => yVal_inj 3 pi3N e3N pat3_valid K u1 u2 h1 h2 h,
    fun y h1 h2 => yVal_surj 3 pi3N e3N pat3_valid K y h1 h2⟩

/-- **`MIN-ALL`:** along n = 2·3^K·M (M ≥ 2) some permutation of 1…n has at most a_K·M² + 2·9^K(2M − 1) + 2·3^K·M
    distinct run sums, so g(n) ≤ a_K n²/(4·9^K) + O(n) at every K. -/
theorem min_side_bound (K M : Nat) (hM : 2 ≤ M) :
    ∃ π : Nat → Nat, IsPerm (2 * 3 ^ K * M) π ∧
      distinctSumCount (2 * 3 ^ K * M) π ≤ a K * (M * M) + 2 * (3 ^ K * (3 ^ K * (2 * M - 1))) + 2 * 3 ^ K * M :=
  ⟨laneSeq K M, lane_isPerm K M hM, lane_upper K M (by omega)⟩

end E34LaneConstant

#print axioms E34LaneConstant.lane_constant
#print axioms E34LaneConstant.lane_constant_n
#print axioms E34LaneConstant.lane_isPerm
#print axioms E34LaneConstant.min_side_bound
#print axioms E34LaneConstant.link
#print axioms E34LaneConstant.F_eq
